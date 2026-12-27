import BCone
import BPeriod
open Filter Topology P2B
noncomputable section
namespace P3
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev Lie := Fin 3 → ℝ

/-- Pointwise coordinate data at x on the positive cone. U is the differential
of the torus action along each orbit. Movements need only stay in the open chart
as germs. The equations are the parallel form, radial derivative, infinitesimal
action and tensor transport equations, before introducing a moment map. -/
structure ConeData (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  x : V
  r : ℝ
  pos : 0 < r
  R : V → V
  G : V →L[ℝ] V →L[ℝ] ℝ
  J : V →L[ℝ] V
  complex : ∀ v, J (J v) = -v
  iso : ∀ v w, G (J v) (J w) = G v w
  sym : ∀ v w, G v w = G w v
  positive : ∀ v, v ≠ 0 → 0 < G v v
  normR : G (R x) (R x) = r^2
  Ω : V → V →L[ℝ] V →L[ℝ] ℝ
  compat : ∀ v w, Ω x v w = G (J v) w
  Γ : V → V → V
  torsion : ∀ v w, Γ v w = Γ w v
  dΩ : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ
  dR : V →L[ℝ] V
  form_smooth : HasFDerivAt Ω dΩ x
  radial_smooth : HasFDerivAt R dR x
  parallel : ∀ v u w, dΩ v u w = Ω x (Γ v u) w + Ω x u (Γ v w)
  radial : ∀ v, dR v + Γ v (R x) = v
  X : Lie → V → V
  b : Lie
  reeb : X b x = J (R x)
  dX : Lie → V →L[ℝ] V
  smooth : ∀ u, HasFDerivAt (X u) (dX u) x
  γ : Lie → ℝ → V
  U : Lie → ℝ → V → V
  start : ∀ u, γ u 0 = x
  unit : ∀ u v, U u 0 v = v
  orbit : ∀ u, HasDerivAt (γ u) (X u x) 0
  mixed : ∀ u v, HasDerivAt (fun t => U u t v) (dX u v) 0
  form_action : ∀ u v, ∀ᶠ t in 𝓝 (0:ℝ),
    Ω (γ u t) (R (γ u t)) (U u t v) = Ω x (R x) v
  abelian : ∀ u w, ∀ᶠ t in 𝓝 (0:ℝ), U u t (X w x) = X w (γ u t)

namespace ConeData
variable (d : ConeData V)
def mu (u : Lie) (y : V) := (1/2:ℝ) * d.Ω y (d.R y) (d.X u y)
def eta (v : V) := d.G (d.J (d.R d.x)) v / d.r^2

theorem skew (v w : V) : d.Ω d.x v w = -d.Ω d.x w v := by
  rw [d.compat,d.compat,d.sym (d.J w),← d.iso v (d.J w),d.complex,map_neg,neg_neg]

theorem primitive :
    ∃ B : V →L[ℝ] V →L[ℝ] ℝ, HasFDerivAt (liouville d.Ω d.R) B d.x ∧
      ∀ v w, B v w - B w v = d.Ω d.x v w := by
  let B := (1/2:ℝ) • ((d.Ω d.x).comp d.dR + d.dΩ.flip (d.R d.x))
  refine ⟨B,(d.form_smooth.clm_apply d.radial_smooth).const_smul (1/2:ℝ),?_⟩
  have step (v w : V) : B v w = (1/2:ℝ) * (d.Ω d.x v w + d.Ω d.x (d.R d.x) (d.Γ v w)) := by
    change (1/2:ℝ) * (d.Ω d.x (d.dR v) w + d.dΩ v (d.R d.x) w) = _
    rw [d.parallel,← add_assoc,← add_apply,← map_add,d.radial]
  intro v w
  rw [step,step,d.torsion w,d.skew w v]
  ring

theorem localMoment (u w : Lie) :
    d.mu u d.x = d.r^2/2 * d.eta (d.X u d.x) ∧
    d.mu d.b d.x = d.r^2/2 ∧
    HasFDerivAt (d.mu u) (-d.Ω d.x (d.X u d.x)) d.x ∧
    (∀ v, fderiv ℝ (d.mu u) d.x v = d.G (-d.J (d.X u d.x)) v) ∧
    (∀ᶠ t in 𝓝 (0:ℝ), d.mu u (d.γ w t) = d.mu u d.x) ∧
    d.Ω d.x (d.X u d.x) (d.X w d.x) = 0 := by
  have df : HasFDerivAt (d.mu u) (-d.Ω d.x (d.X u d.x)) d.x :=
    coneMoment d.x d.Ω d.R (d.X u) d.Γ d.torsion d.skew d.dΩ d.dR (d.dX u)
      d.form_smooth d.radial_smooth (d.smooth u) d.parallel d.radial
      (d.γ u) (d.U u) (d.start u) (d.unit u) (d.orbit u) (d.mixed u) (d.form_action u)
  have inv : ∀ᶠ t in 𝓝 (0:ℝ), d.mu u (d.γ w t) = d.mu u d.x := by
    filter_upwards [d.form_action w (d.X u d.x), d.abelian w u] with t a b
    rw [b] at a
    rw [mu,mu,a]
  refine ⟨?_,?_,df,?_,inv,orbitIsotropic _ _ _ _ _ df _ (d.start w) (d.orbit w) inv⟩
  · rw [mu,eta,d.compat]
    have hn := d.pos.ne'
    field_simp
  · rw [mu,d.reeb,d.compat,d.iso,d.normR]
    ring
  · intro v
    rw [df.fderiv,map_neg]
    simp only [ContinuousLinearMap.neg_apply,d.compat]

end ConeData
#check ConeData.primitive
#print axioms ConeData.primitive
#check ConeData.localMoment
#print axioms ConeData.localMoment
end P3
