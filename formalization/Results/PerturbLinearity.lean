import Results.PerturbSource
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set Filter MeasureTheory Lifted
open scoped Topology
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {α : ℝ}

def solve (u : Source α) := localized (data u)

theorem solve_int (hα : 0 < α) (u : Source α) (x : E) :
    Integrable (fun z => data u z * shortKernel (x-z)) := by
  have h := short_integrable.comp_sub_left x
  refine (h.abs.const_mul ‖u‖).mono' ((data_cont hα u).aestronglyMeasurable.mul h.1) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((data_bound u).1 z trivial) (abs_nonneg _)

theorem solve_sub (hα : 0 < α) (u v : Source α) : solve (u-v) = solve u - solve v := by
  funext x
  change (∫ z, (data u z - data v z) * shortKernel (x-z)) =
    (∫ z, data u z * shortKernel (x-z)) - ∫ z, data v z * shortKernel (x-z)
  simp_rw [sub_mul]
  exact integral_sub (solve_int hα u x) (solve_int hα v x)

theorem jet_sub {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : E → V} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    fderiv ℝ (u-v) = fderiv ℝ u - fderiv ℝ v :=
  funext fun x => (hu x).hasFDerivAt.sub (hv x).hasFDerivAt |>.fderiv

theorem solve_differences (hα : 0 < α) (hl : α < 1) (u v : Source α) :
    fderiv ℝ (solve (u-v)) = fderiv ℝ (solve u) - fderiv ℝ (solve v) ∧
    fderiv ℝ (fderiv ℝ (solve (u-v))) =
      fderiv ℝ (fderiv ℝ (solve u)) - fderiv ℝ (fderiv ℝ (solve v)) := by
  obtain ⟨_,_,h⟩ := localized_jet hα hl
  have j (a : Source α) (x : E) := (h (norm_nonneg _) (data_cont hα a) (data_bound a)).1 x trivial
  have e : fderiv ℝ (solve (u-v)) = fderiv ℝ (solve u) - fderiv ℝ (solve v) := by
    rw [solve_sub hα]
    exact jet_sub (fun x => (j u x).1) (fun x => (j v x).1)
  refine ⟨e,?_⟩
  rw [e]
  exact jet_sub (fun x => (j u x).2.1) (fun x => (j v x).2.1)

#print axioms solve_differences
end PolarVolumes.Schauder.Newton
