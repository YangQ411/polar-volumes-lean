import Results.EinsteinSection
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory Dynamics
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 440000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)


open Flow Comparison Transfer

def radians (s : Space) : Reduction.T := flow s (turns 1)

theorem radians_surjective : Function.Surjective radians := by
  intro t
  have hs (i : Fin 3) : ∃ x : ℝ, (x : UnitAddCircle) = t i :=
    QuotientAddGroup.mk_surjective (t i)
  choose x hx using hs
  refine ⟨fun i => 2*π*x i,?_⟩
  funext i
  change ((1/(2*π) * (2*π*x i) : ℝ) : UnitAddCircle) = t i
  rw [show 1/(2*π) * (2*π*x i) = x i by field_simp]
  exact hx i

theorem radians_period (s : Space) :
    radians s = 0 ↔ ∀ i, ∃ k : ℤ, s i = 2*π*k := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  change ((1/(2*π) * s i : ℝ) : UnitAddCircle) = 0 ↔ _
  change QuotientAddGroup.mk (s:=AddSubgroup.zmultiples (1:ℝ)) (1/(2*π) * s i) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff,AddSubgroup.mem_zmultiples_iff]
  apply exists_congr
  intro k
  rw [zsmul_eq_mul,mul_one]
  constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith

theorem angle_diagonal_smooth :
    ContDiff ℝ ∞ (fun p : Space × W => P.diagonal (compact (radians p.1)) p.2) := by
  apply contDiff_pi.mpr
  intro i
  have h : ContDiff ℝ ∞ (fun p : Space × W => (frequency p.1 (P.weights i) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞
      (fun p : Space × W => frequency p.1 (P.weights i)) by unfold frequency; fun_prop)
  simp only [Patch.diagonal,radians,compact_χ,phase]
  fun_prop

theorem unit_add (t s : Reduction.T) (l : UnitLevel c.choose) :
    action c.choose c.choose_spec.2.1 (t+s) l =
      action c.choose c.choose_spec.2.1 t (action c.choose c.choose_spec.2.1 s l) :=
  Subtype.ext (twist_add t s _)

theorem unit_zero (l : UnitLevel c.choose) :
    action c.choose c.choose_spec.2.1 0 l = l := Subtype.ext (twist_zero _)

theorem unit_period {σ : Reduction.Splitting v} (h : EquivariantBridge σ) (s : Space) :
    (∀ l, action c.choose c.choose_spec.2.1 (radians s) l = l) ↔
      ∀ i, ∃ k : ℤ, s i = 2*π*k := by
  rw [← radians_period]
  constructor
  · intro hs
    apply (effective c.choose_spec.2.1 c.choose_spec.2.2.2.1 h).injective
    exact ContinuousMap.ext fun l => (hs l).trans (unit_zero c l).symm
  · intro hs
    rw [hs]
    exact unit_zero c

theorem orbit_radians (s : ℝ) :
    orbit c.choose c.choose_spec.2.1 z s =
      action c.choose c.choose_spec.2.1 (radians (s • direction z)) := by
  unfold orbit
  congr 1
  ext i
  simp [radians,flow,turns]
  ring_nf

theorem euler_overlap {t : W} (ht : t ∈ P.overlap Q) :
    fderiv ℂ (P.transition Q) t (P.eulerField z t) =
      Q.eulerField z (P.transition Q t) := by
  have hd := (P.analytic_transition Q _ ht).differentiableAt
  have hf := (hd.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (P.radial_chart_derivative z t) (P.radial_origin z t).symm
  have hq := Q.radial_chart_derivative z (P.transition Q t)
  simp only [Function.comp_def,P.equivariant Q ht (uniformize_torus _)] at hf
  rw [hd.fderiv_restrictScalars ℝ] at hf
  exact hf.unique hq

#print axioms unit_period
#print axioms euler_overlap
end PolarVolumes.Analytic.LinkIntegral
