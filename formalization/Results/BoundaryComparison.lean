import Results.BoundaryTransfer

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Input Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology
open PentagonToric (Vec)

def inCorner (T : Plane ≃ₗ[ℝ] Plane) (M : Mat₂) : Mat₂ :=
  (linearPart T.symm)ᵀ * M * linearPart T.symm

theorem undoCorner (T : Plane ≃ₗ[ℝ] Plane) (M : Mat₂) :
    M = (linearPart T)ᵀ * inCorner T M * linearPart T := by
  rw [inCorner,← linearPart_inv,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.transpose_mul,Matrix.nonsing_inv_mul _ (linearPart_unit T),Matrix.transpose_one,
    Matrix.one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (linearPart_unit T),Matrix.mul_one]

theorem dual_eval (g : Plane → Plane) (q d : Plane) :
    d ⬝ᵥ (dualMatrix g q *ᵥ d) = dot (fderiv ℝ g q d) d := by
  rw [dualMatrix,LinearMap.toMatrix'_mulVec,dotProduct_comm]
  simp only [dotProduct,Fin.sum_univ_two,dot]
  rfl

theorem corner_order {K : Set Plane} (T : Plane ≃ₗ[ℝ] Plane) (U V : Barrier K)
    (q : Plane) (hq : q ∈ interior K) {a b : ℝ}
    (h : ∀ d, a * dot (fderiv ℝ U.g q d) d ≤ b * dot (fderiv ℝ V.g q d) d) :
    a • inCorner T (dualMatrix U.g q) ≤ b • inCorner T (dualMatrix V.g q) := by
  have hu := dual_pos U q hq
  have hv := dual_pos V q hq
  have he : (b • dualMatrix V.g q - a • dualMatrix U.g q).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(hv.isHermitian.smul (show IsSelfAdjoint b from star_trivial _)).sub
        (hu.isHermitian.smul (show IsSelfAdjoint a from star_trivial _)),?_⟩
    intro d
    rw [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
      dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      dual_eval,dual_eval,sub_nonneg]
    exact h d
  have hc := he.conjTranspose_mul_mul_same (linearPart T.symm)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul] at hc
  exact Matrix.le_iff.mpr hc

variable {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → Vec) (F : Fan ι) (z : Plane)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) {B R : ℝ} {f g : Plane → ℝ}
    (U V : Barrier (body v z)) (hw : V.g = Reference.g v F z)
    (A : Primal (body v z) f U.q) (G : Primal (body v z) g V.q)
    (h : Gap.Trace.Estimate f g B R)

include hv hz hw A G h in
/-- The constants of the same-moment estimate pass through an arbitrary
invertible affine chart and extend across both polar axes. -/
theorem family_transfer (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane)
    (D : Set Plane) (hD : IsOpen D) (S₀ S : Plane → Mat₂)
    (h₀ : ContinuousOn S₀ (D ∩ quadrant)) (hS : ContinuousOn S (D ∩ quadrant))
    (hc : ∀ t ∈ D, (∀ i, 0 < t i) → let q := fromCorner T q₀ t
      q ∈ interior (body v z) ∧
      inCorner T (dualMatrix V.g q) = (diagonal t)⁻¹ + S₀ t ∧
      inCorner T (dualMatrix U.g q) = (diagonal t)⁻¹ + S t)
    (w : Fin 2 → ℂ) (hw' : y w ∈ D) :
    ((1/B)/(R*B)) • block (L w) (S₀ (y w)) ≤ block (L w) (S (y w)) ∧
    block (L w) (S (y w)) ≤ ((R*B)/(1/B)) • block (L w) (S₀ (y w)) := by
  have hp := Gap.Trace.factor_pos U V A G h
  have hk : 1/B ≤ R*B := by
    have e : Gap.e 0 ≠ 0 := by simp [Gap.e]
    have q := (h.2 0).2.1 (Gap.e 0)
    have hh := q.1.trans q.2
    rw [Gap.Trace.primal_Q G] at hh
    exact le_of_mul_le_mul_right hh (G.positive 0 _ e)
  apply facet_comparison hD h₀ hS ((div_le_one hp).mpr hk)
    ((one_le_div (one_div_pos.mpr h.1)).mpr hk) _ w hw'
  intro t ht ht'
  obtain ⟨hy,hv',hu'⟩ := hc t ht ht'
  rw [← hv',← hu']
  have hc' := Gap.Trace.same_moment v F z hv hz U V hw A G h _ hy
  rw [← hw] at hc'
  constructor
  · simpa only [one_smul] using corner_order T V U _ hy (a := (1/B)/(R*B)) (b := 1) (fun d => by simpa only [one_mul] using (hc' d).1)
  · simpa only [one_smul] using corner_order T U V _ hy (a := 1) (b := (R*B)/(1/B)) (fun d => by simpa only [one_mul] using (hc' d).2)

#print axioms undoCorner
#print axioms family_transfer

end PolarVolumes.LocalLift
