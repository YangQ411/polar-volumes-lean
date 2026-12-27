import Results.TraceMatrixBasis
import Results.TraceCovariance
import Results.TraceFormula

noncomputable section
namespace PolarVolumes.RealTrace
open Area Gap Matrix
open scoped ContDiff

variable {f g : Plane → ℝ}

theorem positive_matrix (hf : ContDiff ℝ ∞ f) (hp : Positive f) (x : Plane) :
    (hm f x).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · change (hm f x)ᴴ = hm f x
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact commute hf x i j
  · intro v hv
    rw [star_trivial]
    exact hp x v hv

theorem realize_basis {A : Matrix I I ℝ} (hu : IsUnit A) :
    ∃ B : Plane ≃L[ℝ] Plane, basisMatrix B = A := by
  have hb : Function.Bijective (Matrix.toLin' A) :=
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  let B := (LinearEquiv.ofBijective (Matrix.toLin' A) hb).toContinuousLinearEquiv
  refine ⟨B,?_⟩
  ext i j
  change (A *ᵥ (Pi.single j 1)) i = A i j
  rw [Matrix.mulVec_single_one]
  rfl

theorem normal_diagonal {x : Plane} {d : I → ℝ} (h : hm f x = diagonal d) :
    Normal f x (d 0) (d 1) := by
  constructor
  · change hm f x 0 0 = _
    rw [h, Matrix.diagonal_apply_eq]
  · change hm f x 0 1 = _
    rw [h]
    exact Matrix.diagonal_apply_ne d (by decide)
  · change hm f x 1 1 = _
    rw [h, Matrix.diagonal_apply_eq]

/-- Choose a fixed real linear change at x. Differentiation of either
pullback uses this one constant map, with no derivative of the choice. -/
theorem normal_frame (hf : ContDiff ℝ ∞ f) (hp : Positive f) (hg : ContDiff ℝ ∞ g)
    (hq : Positive g) (x : Plane) :
    ∃ (B : Plane ≃L[ℝ] Plane) (p q : ℝ), 0 < p ∧ 0 < q ∧
      Normal (f ∘ B) (B.symm x) 1 1 ∧ Normal (g ∘ B) (B.symm x) p q := by
  obtain ⟨A,d,hu,hd,h₁,h₂⟩ := simultaneous_change (positive_matrix hf hp x)
    (positive_matrix hg hq x)
  obtain ⟨B,hB⟩ := realize_basis hu
  refine ⟨B,d 0,d 1,hd 0,hd 1,?_,?_⟩
  · apply normal_diagonal (d := fun _ => 1)
    rw [hm_pull B hf, B.apply_symm_apply, hB, h₁, Matrix.diagonal_one]
  · apply normal_diagonal
    rw [hm_pull B hg, B.apply_symm_apply, hB, h₂]

#print axioms positive_matrix
#print axioms realize_basis
#print axioms normal_diagonal
#print axioms normal_frame
end PolarVolumes.RealTrace
