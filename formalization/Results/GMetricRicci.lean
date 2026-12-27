import Results.FMetricConstruct
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

open OpenPath Expo

/-- The project curvature convention differentiates the log determinant.
The usual Ricci form has the opposite sign. -/
theorem fixed_ricci_form_II {U : Patch} (f φ : Z4 → ℝ) (b t : ℝ)
    (hf : ∀ y ∈ U.dom, ContDiffAt ℝ ∞ f y)
    (hφ : ∀ y ∈ U.dom, ContDiffAt ℝ ∞ φ y)
    (hD : ∀ y ∈ U.dom, 0 < determinant (complexHess f y))
    (he : ∀ y ∈ U.dom, Real.log (determinant (complexHess f y)) =
      b - (3*t)*f y - (3*(1-t))*φ y) :
    ∃ m : Metric U, (∀ (y : U.dom) i j, ev y (m.G i j) = OpenPath.matrix (complexHess f y) j i) ∧
      ∀ j i, m.P j i = -(cn (3*t:ℂ) * m.G j i) - cn (3*(1-t):ℂ) * B j (D i (rlift φ hφ)) := by
  let L := fun y => b - (3*t)*f y - (3*(1-t))*φ y
  have hL : ∀ y ∈ U.dom, ContDiffAt ℝ ∞ L y := fun y hy =>
    (contDiffAt_const.sub (contDiffAt_const.mul (hf y hy))).sub (contDiffAt_const.mul (hφ y hy))
  obtain ⟨m,hg,hm,hp⟩ := metric_of_potential (U:=U) f L hf hL hD he
  have H : rlift L (U:=U) hL =
      cn b - cn (3*t:ℂ) * rlift f hf - cn (3*(1-t):ℂ) * rlift φ hφ := by
    apply fn_ext
    intro y
    simp [L]
  refine ⟨m,hm,?_⟩
  intro j i
  rw [hp,H,hg]
  simp only [B,D,map_sub,wir_mul,wir_cn,zero_mul,zero_add,zero_sub,map_neg]

#print axioms fixed_ricci_form_II
end PolarVolumes.LocalLift.Calabi
