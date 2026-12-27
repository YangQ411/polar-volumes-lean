import Results.FCompactTensor
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set Matrix
open scoped Topology ContDiff Matrix MatrixOrder Kronecker ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000


lemma weight_pos {G H L : Sq ℂ} (hG : G.PosDef) (hH : H.PosDef) (hL : L.PosDef) :
    (weight G H L).PosDef :=
  hL.transpose.kronecker (hH.transpose.kronecker hG)

lemma energy_pos {G H : Sq ℂ} (hG : G.PosDef) (hH : H.PosDef)
    {X : Fam ℂ} (hx : X ≠ 0) : 0 < (energy G H X).re := by
  rw [energy,pair_form]
  exact (weight_pos hG hH hH).re_dotProduct_pos (tensor_ne hx)

lemma energy_nonneg {G H : Sq ℂ} (hG : G.PosDef) (hH : H.PosDef)
    (X : Fam ℂ) : 0 ≤ (energy G H X).re := by
  rw [energy,pair_form]
  exact (weight_pos hG hH hH).posSemidef.re_dotProduct_nonneg _

lemma gain_pos {G H : Sq ℂ} (hG : G.PosDef) (hH : H.PosDef)
    {X : Fam ℂ} (hx : X ≠ 0) : 0 < (traceGain G H X).re := by
  have h := fam_form G 1 H X X
  simp only [Matrix.mul_one] at h
  rw [traceGain,h]
  exact (weight_pos hG Matrix.PosDef.one hH).re_dotProduct_pos (tensor_ne hx)

theorem frame_pos (G H : Sq ℂ) (hG : G.PosDef) (hH : H.PosDef)
    (X : Ix → Fam ℂ) : 0 ≤ (frameSq G H X).re := by
  have h := product_form Hᵀ (weight G H H) (fun i => tensor (X i)) (fun i => tensor (X i))
  simp only [Matrix.transpose_apply] at h
  unfold frameSq
  rw [Finset.sum_comm]
  simp only [pair_form,h]
  exact (hH.transpose.kronecker (weight_pos hG hH hH)).posSemidef.re_dotProduct_nonneg _

theorem dual_pos (G H : Sq ℂ) (hG : G.PosDef) (hH : H.PosDef)
    (X : Ix → Fam ℂ) : 0 ≤ (dualSq G H X).re := by
  have h := product_form H (weight G H H) (fun i => tensor (X i)) (fun i => tensor (X i))
  simp only [dualSq,pair_form,h]
  exact (hH.kronecker (weight_pos hG hH hH)).posSemidef.re_dotProduct_nonneg _

#print axioms frame_pos
#print axioms dual_pos
#print axioms gain_pos
#print axioms energy_pos
end PolarVolumes.LocalLift.Calabi