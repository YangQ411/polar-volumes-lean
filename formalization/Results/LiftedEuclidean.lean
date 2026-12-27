import Results.LiftDifferential
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
namespace PolarVolumes.LocalLift
open MeasureTheory
open scoped RealInnerProductSpace Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

abbrev LiftEuclideanFour := EuclideanSpace ℝ (Fin 4)

def euclidean (z : Fin 2 → ℂ) : LiftEuclideanFour :=
  WithLp.toLp 2 ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]

theorem euclidean_volume : MeasurePreserving euclidean volume volume := by
  have m := (PiLp.volume_preserving_toLp (Fin 4)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin 4 => ℝ)
      (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).comp
      ((volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 2 => ℝ)).comp
        ((Complex.volume_preserving_equiv_pi.prod Complex.volume_preserving_equiv_pi).comp
          (volume_preserving_finTwoArrow ℂ))))
  convert m using 1
  funext z
  ext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).surjective i
  simp only [Function.comp_apply,PiLp.toLp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  cases j with
  | inl j => fin_cases j <;> rfl
  | inr j => fin_cases j <;> rfl

theorem euclidean_inner (z w : Fin 2 → ℂ) :
    ⟪euclidean z,euclidean w⟫ = realVec z ⬝ᵥ realVec w := by
  simp [PiLp.inner_apply,euclidean,Fin.sum_univ_succ,dotProduct,realVec,Fintype.sum_prod_type]
  ring

theorem euclidean_norm (z : Fin 2 → ℂ) :
    ‖euclidean z‖^2 = ‖z 0‖^2 + ‖z 1‖^2 := by
  rw [← real_inner_self_eq_norm_sq,euclidean_inner]
  simp [dotProduct,realVec,Fintype.sum_prod_type,Fin.sum_univ_two,
    Complex.sq_norm,Complex.normSq_apply]

def fourMap : (Fin 2 → ℂ) ≃ₗ[ℝ] LiftEuclideanFour where
  toFun := euclidean
  invFun := fun x => ![⟨x 0,x 1⟩,⟨x 2,x 3⟩]
  left_inv := by intro x; funext i; fin_cases i <;> rfl
  right_inv := by intro x; ext i; fin_cases i <;> rfl
  map_add' := by intro x y; ext i; fin_cases i <;> rfl
  map_smul' := by intro c x; ext i; fin_cases i <;> simp [euclidean]

def fourEquiv : (Fin 2 → ℂ) ≃L[ℝ] LiftEuclideanFour := fourMap.toContinuousLinearEquiv

#print axioms euclidean_volume
#print axioms euclidean_inner
#print axioms euclidean_norm
#print axioms fourEquiv
end PolarVolumes.LocalLift
