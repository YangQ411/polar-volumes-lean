import Results.FMetricCompare
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000


namespace Expo
open OpenPath


def blockForm (H : OpenPath.Block ℝ) (z w : ℂ) : ℝ :=
    (star z * (OpenPath.matrix H 0 0 * z + OpenPath.matrix H 0 1 * w) +
      star w * (OpenPath.matrix H 1 0 * z + OpenPath.matrix H 1 1 * w)).re

theorem block_positive {A : OpenPath.Block ℝ} (ha : 0 < A.a) (hd : 0 < determinant A)
    (z w : ℂ) : 0 ≤ blockForm A z w := by
  by_cases h : z ≠ 0 ∨ w ≠ 0
  · exact (positive A ha hd z w h).le
  push Not at h
  simp [blockForm,h.1,h.2]

/-- Trace and minor bounds give two-sided ellipticity, including points on the axes. -/
theorem hermitian_bounds {m C : ℝ} (hm : 0 < m) (hC : 0 < C)
    (H : OpenPath.Block ℝ) (ha : m ≤ H.a) (hd : m ≤ determinant H)
    (ht : blockTrace H ≤ C) :
    Positive H ∧ ∀ z w : ℂ,
      m / (C+1) * (‖z‖^2 + ‖w‖^2) ≤ blockForm H z w ∧
      blockForm H z w ≤ (C+1) * (‖z‖^2 + ‖w‖^2) := by
  have ha' := hm.trans_le ha
  have hd' := hm.trans_le hd
  unfold blockTrace at ht
  have hd₁ : 0 < H.d := by
    apply pos_of_mul_pos_right _ ha'.le
    unfold determinant at hd'
    nlinarith [sq_nonneg H.c,sq_nonneg H.e]
  let δ := m / (C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδm : δ * (C+1) = m := div_mul_cancel₀ _ (by positivity)
  have hδC : δ * (H.a+H.d) < m := (mul_lt_mul_of_pos_left
    (ht.trans_lt (lt_add_one C)) hδ).trans_eq hδm
  let L : OpenPath.Block ℝ := ⟨H.a-δ,H.d-δ,H.c,H.e⟩
  let U : OpenPath.Block ℝ := ⟨(C+1)-H.a,(C+1)-H.d,-H.c,-H.e⟩
  have hL : 0 < determinant L := by
    unfold determinant at hd ⊢
    dsimp only [L]
    nlinarith [sq_nonneg δ]
  have hU : 0 < determinant U := by
    unfold determinant at hd ⊢
    dsimp only [U]
    nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ C+1)]
  have hLa : 0 < L.a := by
    dsimp only [L]
    nlinarith [mul_pos hδ hC]
  have hUa : 0 < U.a := by dsimp only [U]; linarith
  refine ⟨positive H ha' hd',fun z w => ⟨?_,?_⟩⟩
  · apply sub_nonneg.mp
    have he : blockForm H z w - δ * (‖z‖^2 + ‖w‖^2) = blockForm L z w := by
      simp [blockForm,OpenPath.matrix,L,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      ring
    exact (block_positive hLa hL z w).trans_eq he.symm
  · apply sub_nonneg.mp
    have he : (C+1) * (‖z‖^2 + ‖w‖^2) - blockForm H z w = blockForm U z w := by
      simp [blockForm,OpenPath.matrix,U,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      ring
    exact (block_positive hUa hU z w).trans_eq he.symm

#print axioms hermitian_bounds
end Expo
end PolarVolumes.LocalLift
