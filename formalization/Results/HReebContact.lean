import Results.HReebLift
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


theorem contact_horizontal (x u : Domain) (hu : u ≠ 0)
    (hη : levelEta c cov hp P a e x ![u] = 0) :
    ∃ w, levelEta c cov hp P a e x ![w] = 0 ∧
      extDeriv (levelEta c cov hp P a e) x ![u,w] = 2 * levelMetric c cov hp P a e x u u ∧
      0 < extDeriv (levelEta c cov hp P a e) x ![u,w] := by
  let L := liftChart c cov hp P a e
  let D := fderiv ℝ L x
  let F := c.choose ∘ P.write
  have ht : fderiv ℝ F (L x) (D u) = 0 := (realization c cov hp P a e x u).property
  have hw : Complex.I • D u ∈ LinearMap.range D.toLinearMap := by
    rw [lift_tangent]
    rw [levelEta_apply,eta_eq,neg_eq_zero] at hη
    exact hη
  obtain ⟨w,he⟩ := hw
  change D w = Complex.I • D u at he
  have hp' := metric_pos c cov hp P a e x u hu
  have hf : ContDiffAt ℝ 2 F (L x) :=
    (c.choose_spec.2.2.2.2.2 P _ (lift_cyl c cov hp P a e x)).1.of_le (by simp)
  have hd : extDeriv (levelEta c cov hp P a e) x ![u,w] =
      2 * levelMetric c cov hp P a e x u u := by
    refine (levelEta_d c cov hp P a e x u w).trans ?_
    change extDeriv (eta F) (L x) ![D u,D w] = _
    rw [he,d_eta,normalized_compatible hf]
    rfl
  refine ⟨w,?_,hd,hd.symm ▸ mul_pos (by norm_num) hp'⟩
  rw [levelEta_apply,eta_eq]
  change -fderiv ℝ F (L x) (Complex.I • D w) = 0
  rw [he,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,ht,neg_zero,neg_zero]

theorem eta_coefficient_smooth (u : Domain) :
    ContDiff ℝ ∞ (fun x => levelEta c cov hp P a e x ![u]) := by
  let L := liftChart c cov hp P a e
  have hl : ContDiff ℝ ∞ L := lift_smooth c cov hp P a e
  have hd : ContDiff ℝ ∞ (fderiv ℝ L) := hl.fderiv_right (by simp)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hf : ContDiffAt ℝ ∞ (c.choose ∘ P.write) (L x) :=
    (c.choose_spec.2.2.2.2.2 P _ (lift_cyl c cov hp P a e x)).1
  have hdf := hf.fderiv_right (m:=∞) (by simp)
  simp only [levelEta_apply,eta_eq]
  exact ((hdf.comp x hl.contDiffAt).clm_apply
    (J.contDiff.contDiffAt.comp x (hd.clm_apply contDiff_const).contDiffAt)).neg

theorem levelXi_unit (x : Domain) :
    levelMetric c cov hp P a e x (levelXi c cov hp P a e x) (levelXi c cov hp P a e x) = 1 := by
  rw [← levelXi_dual]
  exact ((levelXi_unique c cov hp P a e x _).mpr rfl).1

#print axioms contact_horizontal
#print axioms eta_coefficient_smooth
end PolarVolumes.Analytic.LinkIntegral
