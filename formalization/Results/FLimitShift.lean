import Results.EPathForce
import Results.ERebuildMove
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


theorem normalize_shift_first {K : Set Plane} {f f₀ : Plane → ℝ} {p p₀ : Plane → Plane}
    (T : Target K) (B : Primal K f₀ p₀) (P : Primal K f p) :
    ∃ b, Normalized (fun x => f x - b) f₀ p₀ := by
  let m := jacMeasure p₀
  let r := (m.real univ)
  have hr : 0 < r := by rw [show r = (jacMeasure p₀).real univ from rfl,measureReal_def,B.total T]; exact T.balanced.1
  have : IsFiniteMeasure (jacMeasure p₀) :=
    ⟨by rw [B.total T]; exact T.compact.measure_lt_top⟩
  let b := (∫ x, f x - f₀ x ∂jacMeasure p₀) / r
  refine ⟨b,?_⟩
  rw [Normalized,← B.jac_integral T (fun x => f x - b - f₀ x)]
  simp_rw [sub_right_comm (f _) b]
  rw [integral_sub (P.diff_integrable T B) (integrable_const b),integral_const,smul_eq_mul]
  exact sub_eq_zero.mpr (mul_div_cancel₀ _ hr.ne').symm

theorem baseGrad_of_cot {f : Plane → ℝ} {g : Plane → Plane}
    (he : ∀ x, HasFDerivAt f (cot (g x)) x) : baseGrad f = g := by
  funext x i
  rw [baseGrad,(he x).fderiv,cot_apply]
  fin_cases i <;> simp [dot,Pi.single_apply]

theorem jacobian_comp_at {p q : Plane → Plane} {x : Plane}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q (p x)) :
    jacobian (q ∘ p) x = jacobian q (p x) * jacobian p x := by
  rw [jacobian,fderiv_comp x hq hp]
  exact LinearMap.det_comp _ _

theorem compact_growth_add {K : Set Plane} {f : Plane → ℝ} {p : Plane → Plane}
    (T : Target K) (P : Primal K f p) (w : Plane → ℝ) (hw : Continuous w) :
    Growth K (fun x => f x + w (p x)) := by
  obtain ⟨M,hM⟩ := T.compact.exists_bound_of_continuousOn hw.continuousOn
  have hm (x) : |w (p x)| ≤ M := hM _ (interior_subset
    (by rw [← P.image T]; exact mem_range_self x))
  constructor
  · obtain ⟨C,hC⟩ := P.growth.lower
    exact ⟨C+M,fun x y hy => by linarith [hC x y hy,(abs_le.mp (hm x)).1]⟩
  · obtain ⟨C,hC⟩ := P.growth.upper
    refine ⟨C+M,fun x => ?_⟩
    obtain ⟨y,hy,he⟩ := hC x
    exact ⟨y,hy,by linarith [(abs_le.mp (hm x)).2]⟩

#print axioms normalize_shift_first
#print axioms baseGrad_of_cot
#print axioms jacobian_comp_at
#print axioms compact_growth_add
end PolarVolumes.LocalLift
