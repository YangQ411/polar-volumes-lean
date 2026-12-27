import Results.FCalabiPair
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set Matrix
open scoped Topology ContDiff Matrix MatrixOrder Kronecker ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {n : Type} [Fintype n]

def flat (X : Ix → n → ℂ) (p : Ix × n) : ℂ := X p.1 p.2

lemma product_form (A : Sq ℂ) (B : Matrix n n ℂ) (X Y : Ix → n → ℂ) :
    (∑ i, ∑ j, A i j * (star (X i) ⬝ᵥ (B *ᵥ Y j))) =
    star (flat X) ⬝ᵥ ((A ⊗ₖ B) *ᵥ flat Y) := by
  simp only [dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Pi.star_apply,flat,
    Matrix.kroneckerMap_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

def array (X : Sq ℂ) := flat (fun i j => X j i)

lemma trace_form (G H X Y : Sq ℂ) :
    (Xᴴ * G * Y * H).trace = star (array X) ⬝ᵥ ((Hᵀ ⊗ₖ G) *ᵥ array Y) := by
  unfold array
  rw [← product_form,Matrix.mul_assoc Xᴴ, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm,Matrix.transpose_apply,Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply, Matrix.mulVec,dotProduct,Pi.star_apply]

def tensor (X : Fam ℂ) := flat (fun i => array (X i))

def weight (G H L : Sq ℂ) := Lᵀ ⊗ₖ (Hᵀ ⊗ₖ G)

lemma fam_form (G H L : Sq ℂ) (X Y : Fam ℂ) :
    (∑ i, ∑ j, L i j * ((X j)ᴴ * G * Y i * H).trace) =
      star (tensor X) ⬝ᵥ (weight G H L *ᵥ tensor Y) := by
  unfold tensor weight
  rw [← product_form,Finset.sum_comm]
  simp only [trace_form,Matrix.transpose_apply]

lemma pair_form (G H : Sq ℂ) (X Y : Fam ℂ) :
    pair G H X Y = star (tensor X) ⬝ᵥ (weight G H H *ᵥ tensor Y) :=
  fam_form _ _ _ _ _

lemma tensor_ne {X : Fam ℂ} (hx : X ≠ 0) : tensor X ≠ 0 := by
  intro h
  apply hx
  funext i
  ext a b
  exact congrFun h (i,b,a)

#print axioms pair_form
end PolarVolumes.LocalLift.Calabi