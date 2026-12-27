import Results.EExpoComplex
import Results.EBanachNormalizeJet
noncomputable section
namespace PolarVolumes.LocalLift.PathCompact
open Set Filter MeasureTheory Metric Schauder Sobolev Sobolev.Dirichlet
open scoped Topology ContDiff Matrix MatrixOrder 
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 360000

open OpenPath
def realCofactor (A : OpenPath.Block ℝ) : Matrix Idx Idx ℝ :=
  Matrix.of fun i j =>
    let a := i.1
    let b := i.2
    let c := j.1
    let d := j.2
    (if a = c then (if b = d then (if a = 0 then A.d else A.a) else 0)
     else if b = d then -A.c else if a = b then -A.e else A.e) / 4

lemma cofactor_pos {A : OpenPath.Block ℝ} (ha : 0 < A.a) (hd : 0 < determinant A) :
    (realCofactor A).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · change (realCofactor A)ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> rfl
  intro v hv
  rw [star_trivial]
  let x := v (0,0)
  let y := v (0,1)
  let z := v (1,0)
  let t := v (1,1)
  have he : (4*A.a) * (v ⬝ᵥ (realCofactor A *ᵥ v)) =
      (A.a*z - A.c*x + A.e*y)^2 + (A.a*t - A.e*x - A.c*y)^2 +
      determinant A * (x^2+y^2) := by
    simp [realCofactor,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
      x,y,z,t,determinant]
    ring
  apply pos_of_mul_pos_right _ (show 0 ≤ 4 * A.a by positivity)
  rw [he]
  by_cases h : x = 0 ∧ y = 0
  · rw [h.1,h.2]
    simp only [mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,add_zero]
    have hh : z ≠ 0 ∨ t ≠ 0 := by
      by_contra! hh
      apply hv
      ext ⟨i,j⟩
      fin_cases i <;> fin_cases j
      · exact h.1
      · exact h.2
      · exact hh.1
      · exact hh.2
    rcases hh with hz|ht <;> positivity
  have hp : 0 < x^2+y^2 := by
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => h ⟨hx,hy⟩
      positivity
    positivity
  positivity

def leviJet (H : Lifted.Hess Z4) := levi (axis (0,0)) (axis (0,1)) (axis (1,0)) (axis (1,1)) H

theorem cofactor_contract (A : OpenPath.Block ℝ) (H : Lifted.Hess Z4)
    (hs : ∀ x y, H x y = H y x) :
    mixed A (leviJet H) = ∑ i, ∑ j, realCofactor A i j * H (axis i) (axis j) := by
  simp [Fintype.sum_prod_type,Fin.sum_univ_two,realCofactor,OpenPath.mixed,leviJet,levi]
  rw [hs (axis (1,0)) (axis (0,0)),hs (axis (1,0)) (axis (0,1)),
    hs (axis (1,1)) (axis (0,0)),hs (axis (1,1)) (axis (0,1))]
  ring

#print axioms cofactor_contract
#print axioms cofactor_pos
end PolarVolumes.LocalLift.PathCompact
