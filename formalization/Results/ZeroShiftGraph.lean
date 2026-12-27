import Results.ZeroShiftAnchor
import Results.ZeroShiftControl

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Filter Set Transverse Input Sublevel Gap
open scoped Topology ContDiff RealInnerProductSpace
open PentagonToric (Vec)

variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [CompleteSpace B]
variable (hk : IsCompact K) (W : Plane → DualPlane →L[ℝ] B) (hw : Continuous W)

set_option maxHeartbeats 2400000 in
theorem graph_poincare {D : ℝ}
    (h : ∀ u : tests, ∃ c : ℝ, (∫ y in K, (u.val y - c)^2) ≤
      D * ∫ y in K, ‖W y (fderiv ℝ u.val y)‖^2)
    (m : space hk W hw →L[ℝ] ℝ) (me : m (unitTest hk W hw) ≠ 0) :
    ∃ C : ℝ, ∀ x : space hk W hw,
      ‖x - (m x / m (unitTest hk W hw)) • unitTest hk W hw‖^2 ≤ C * energy (J hk W hw) x x := by
  let e := unitTest hk W hw
  let P := (ContinuousLinearMap.id ℝ (space hk W hw)) - m.smulRight ((m e)⁻¹ • e)
  have hp (x) : P x = x - (m x / m e) • e := by
    simp only [P,sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply,smul_smul,div_eq_mul_inv]
  have he : P e = 0 := by rw [hp,div_self me,one_smul,sub_self]
  let C := ‖P‖^2 * (D+1)
  refine ⟨C,?_⟩
  intro x
  rw [← hp]
  have hc : IsClosed {x | ‖P x‖^2 ≤ C * energy (J hk W hw) x x} := by
    apply isClosed_le
    · fun_prop
    unfold energy
    fun_prop
  refine closure_minimal (s:=(smoothCore hk W hw : Set (space hk W hw))) ?_ hc
    (dense (A hk) (derivL W hk hw) x)
  rintro _ ⟨u,rfl⟩
  obtain ⟨c,hc⟩ := h u
  let t := test (A hk) (derivL W hk hw)
  change ‖P (t u)‖^2 ≤ C * energy (J hk W hw) (t u) (t u)
  have hP : P (t (u - c • one)) = P (t u) := by
    rw [map_sub,map_smul,map_sub,map_smul]
    change P (t u) - c • P e = _
    rw [he,smul_zero,sub_zero]
  have hu : ‖A hk (u-c • one)‖^2 = ∫ y in K, (u.val y - c)^2 := by
    rw [A,realize_norm hk tests.subtype (fun u => (tests_smooth u).continuous)]
    apply integral_congr_ae
    filter_upwards with y
    change ‖u.val y - c * 1‖^2 = _
    rw [mul_one,Real.norm_eq_abs,sq_abs]
  have hg : ‖derivL W hk hw u‖^2 = ∫ y in K, ‖W y (fderiv ℝ u.val y)‖^2 :=
    realize_norm hk (differential W) (smooth_differential W hw) u
  have hd : energy (J hk W hw) (t u) (t u) = ‖derivL W hk hw u‖^2 := by
    rw [test_energy,← real_inner_self_eq_norm_sq]
    rfl
  rw [← hP,hd]
  refine (pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm _) 2).trans ?_
  unfold t C
  rw [mul_pow,norm_test,map_sub (derivL W hk hw),map_smul (derivL W hk hw),deriv_const,smul_zero,sub_zero,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [hu,hg,add_mul,one_mul]
  exact add_le_add hc le_rfl

#print axioms graph_poincare
end PolarVolumes.Linearization.Model