import Results.ReebDerivative

noncomputable section
namespace PolarVolumes.Analytic
open Area Moment Comparison Flow ConeHessian Set Filter Patch Levi
open PentagonToric (Vec)
open scoped ContDiff Topology Real

variable {ι : Type} [Fintype ι] {v : ι → Vec}
variable (Φ : target v → ℝ)

theorem Patch.torus_isometry (P : Patch v) (t : Reduction.T)
    (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) a)
    (inv : ∀ b : Reduction.T, ∀ x, Φ (twist b x) = Φ x)
    (a : W) (ha : a ∈ cylinder) (u w : W) :
    normalizedMetric (Φ ∘ P.write) (P.diagonal (compact t) a)
      (P.diagonal (compact t) u) (P.diagonal (compact t) w) =
    normalizedMetric (Φ ∘ P.write) a u w := by
  let T := P.linearAction (compact t)
  let f := Φ ∘ P.write
  have h : (f ∘ T) =ᶠ[𝓝 a] f := by
    filter_upwards [open_cylinder.eventually_mem ha] with b hb
    change Φ (P.write (P.diagonal (compact t) b)) = Φ (P.write b)
    rw [P.write_diagonal (compact_torus t) hb,compact_act,inv]
  have hh : ContDiffAt ℝ 2 f (T a) :=
    (hs _ (P.diagonal_cylinder (compact_torus t) ha)).of_le (by simp)
  have e := L_comp (T.analyticAt a) hh u w
  rw [T.hasFDerivAt.fderiv] at e
  simp only [L,H,(h.fderiv (𝕜 := ℝ)).fderiv_eq] at e
  rw [metric_apply,metric_apply]
  exact congrArg ((2:ℝ) * ·) e.symm

namespace Dynamics
abbrev UnitLevel := {x : target v // 2 * Φ x = 1}

variable (inv : ∀ b : Reduction.T, ∀ x, Φ (twist b x) = Φ x)


def action (inv : ∀ b : Reduction.T, ∀ x, Φ (twist b x) = Φ x) : C(Reduction.T,C(UnitLevel Φ,UnitLevel Φ)) :=
  let g : C(Reduction.T × UnitLevel Φ,UnitLevel Φ) := {
    toFun := fun p => ⟨twist p.1 p.2.val,by rw [inv,p.2.property]⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      apply continuous_pi
      intro m
      exact ((chi_cont m.val).comp continuous_fst).mul
        ((continuous_apply m).comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd))) }
  g.curry

def orbit (inv : ∀ b : Reduction.T, ∀ x, Φ (twist b x) = Φ x) (z : Plane) (s : ℝ) : C(UnitLevel Φ,UnitLevel Φ) :=
  action Φ inv (flow (direction z) (Transfer.turns s))

omit [Fintype ι] in
lemma commute (z : Plane) (a : Reduction.T) (s : ℝ) (x : target v) :
    twist a (Patch.radial z s x) = Patch.radial z s (twist a x) := by
  rw [← compact_act,Patch.radial]
  apply Subtype.ext
  funext m
  simp only [Patch.radial,act,twist,compact_χ]
  ring

variable {Φ : target v → ℝ}
variable (inv : ∀ b : Reduction.T, ∀ x, Φ (twist b x) = Φ x)
variable {z : Plane} (crossing : ∀ x, ∃! s : ℝ, 2 * Φ (Patch.radial z s x) = 1)
variable {σ : Reduction.Splitting v}
include crossing in
theorem effective (h : EquivariantBridge σ) :
    Topology.IsClosedEmbedding (action Φ inv) := by
  apply (action Φ inv).continuous.isClosedEmbedding
  intro a b e
  obtain ⟨_,_,_,_,_,_,faith⟩ := h
  apply faith
  intro x
  obtain ⟨s,hs,_⟩ := crossing x
  let l : UnitLevel Φ := ⟨Patch.radial z s x,hs⟩
  have he : twist a (Patch.radial z s x) = twist b (Patch.radial z s x) :=
    congrArg (fun g : C(UnitLevel Φ,UnitLevel Φ) => (g l).val) e
  rw [commute,commute] at he
  apply Subtype.ext
  funext m
  have re := congrArg (fun y : target v => y.val m) he
  exact mul_left_cancel₀ (χ_ne (uniformize_torus (Patch.radialLog z s)) m.val) re

include crossing in
theorem orbit_closure (h : EquivariantBridge σ) :
    closure (range (orbit Φ inv z)) = action Φ inv '' closure (range (flow (direction z))) := by
  have hr : range (orbit Φ inv z) = range (action Φ inv ∘ flow (direction z)) := by
    ext g
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨Transfer.turns s,rfl⟩
    · rintro ⟨s,rfl⟩
      refine ⟨s*(2*π),?_⟩
      rw [orbit,Transfer.turns,mul_div_cancel_right₀ _ (by positivity : 2*π ≠ 0)]
      rfl
  rw [hr,range_comp,(effective inv crossing h).closure_image_eq]

theorem orbit_add (t s : ℝ) (x : UnitLevel Φ) :
    orbit Φ inv z (t+s) x = orbit Φ inv z t (orbit Φ inv z s x) := by
  apply Subtype.ext
  change twist (flow (direction z) (Transfer.turns (t+s))) x.val =
    twist (flow (direction z) (Transfer.turns t)) (twist (flow (direction z) (Transfer.turns s)) x.val)
  rw [Transfer.turns,add_div,flow_add,twist_add]
  rfl

theorem orbit_zero (x : UnitLevel Φ) : orbit Φ inv z 0 x = x := by
  apply Subtype.ext
  change twist (flow (direction z) (Transfer.turns 0)) x.val = x.val
  rw [show flow (direction z) (Transfer.turns 0) = 0 by ext i; simp [flow,Transfer.turns]]
  exact twist_zero _

theorem orbit_velocity (P : Patch v) (x : UnitLevel Φ) (s : ℝ)
    (hx : (orbit Φ inv z s x).val ∈ P.source) :
    HasDerivAt (fun t : ℝ => P.read (orbit Φ inv z t x).val)
      (Complex.I • P.eulerField z (P.read (orbit Φ inv z s x).val)) s := by
  have h := P.angular_velocity z _ hx
  have he : HasDerivAt (fun t => t-s) 1 s := (hasDerivAt_id' s).sub_const s
  have a := h.scomp_of_eq s he (by simp)
  have b : (fun t : ℝ => P.read (angular z (t-s) (orbit Φ inv z s x).val)) =
      (fun t => P.read (orbit Φ inv z t x).val) := by
    funext t
    change P.read (orbit Φ inv z (t-s) (orbit Φ inv z s x)).val = _
    rw [← orbit_add,sub_add_cancel]
  simpa only [Function.comp_def,one_smul,b] using a

theorem closure_torus {S : Transverse.Solution (interior (Transverse.body v z))}
    (c : ChartConclusion v z S) (h : EquivariantBridge σ)
    {F : Fan ι} {r d : ℕ} {O : Set T₃} (m : Statement F z r d O) :
    let φ := c.choose
    let τ := c.choose_spec.2.1
    closure (range (orbit φ τ z)) = action φ τ '' O ∧
      Nonempty (↥O ≃ₜ ↥(closure (range (orbit φ τ z)))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ho,_,_⟩ := m
  dsimp only
  rw [orbit_closure _ c.choose_spec.2.2.2.1 h,ho]
  exact ⟨rfl,⟨(effective _ c.choose_spec.2.2.2.1 h).toIsEmbedding.homeomorphImage _⟩⟩

theorem pentagon_link (hz : z ∈ interior PentagonGeometry.fan.body)
    (d : Transverse.Label.Data PentagonToric.ray PentagonGeometry.fan z) :
    let c := (pentagon_chart hz d).1
    Nonempty (T₃ ≃ₜ ↥(closure (range (orbit c.choose c.choose_spec.2.1 z)))) := by
  obtain ⟨e⟩ := (closure_torus (pentagon_chart hz d).1 equivariantP (pentagon_chart hz d).2.1).2
  exact ⟨(Homeomorph.Set.univ T₃).symm.trans e⟩

theorem hexagon_link (hz : z ∈ interior HexagonFan.fan.body)
    (d : Transverse.Label.Data HexagonToric.ray HexagonFan.fan z) :
    let c := (hexagon_chart hz d).1
    Nonempty (T₂ ≃ₜ ↥(closure (range (orbit c.choose c.choose_spec.2.1 z)))) := by
  obtain ⟨_,_,_,_,m,_⟩ := (hexagon_chart hz d).2
  obtain ⟨e⟩ := (closure_torus (hexagon_chart hz d).1 equivariantH m).2
  exact ⟨diagonalHomeomorph.trans e⟩

#print axioms pentagon_link
#print axioms hexagon_link
#print axioms orbit_velocity
end Dynamics
end PolarVolumes.Analytic
