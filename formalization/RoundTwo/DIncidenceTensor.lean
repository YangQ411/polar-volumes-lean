import RoundTwo.DBase
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Universal property of the fibre with a specified projection -/
noncomputable section
namespace RoundTwo.DIncidence
open scoped TensorProduct

variable {R k T B : Type} [CommRing R] [Field k] [CommRing T] [CommRing B]
  [Algebra R k] [Algebra R T] [Algebra ℚ T] [Algebra k B] [Algebra ℚ B]

def restrict (f : k ⊗[R] T →ₐ[k] B) : T →ₐ[ℚ] B :=
  (f.toRingHom.comp (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := T)).toRingHom).toRatAlgHom

theorem restrict_apply (f : k ⊗[R] T →ₐ[k] B) (t : T) :
    restrict f t = f (1 ⊗ₜ[R] t) := rfl

theorem restrict_injective : Function.Injective (restrict (R := R) (k := k) (T := T) (B := B)) := by
  let _ : Algebra R B := ((algebraMap k B).comp (algebraMap R k)).toAlgebra
  let _ : IsScalarTower R k B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro f g h
  apply (AlgHom.liftEquiv R k T B).symm.injective
  exact AlgHom.ext fun t => DFunLike.congr_fun h t

theorem restrict_base (f : k ⊗[R] T →ₐ[k] B) (r : R) :
    restrict f (algebraMap R T r) = algebraMap k B (algebraMap R k r) := by
  let _ : Algebra R B := ((algebraMap k B).comp (algebraMap R k)).toAlgebra
  let _ : IsScalarTower R k B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ((AlgHom.liftEquiv R k T B).symm f).commutes r

theorem restrict_lift (g : T →ₐ[ℚ] B) (h : ∀ r, g (algebraMap R T r) =
    algebraMap k B (algebraMap R k r)) :
    ∃ f : k ⊗[R] T →ₐ[k] B, restrict f = g := by
  let _ : Algebra R B := ((algebraMap k B).comp (algebraMap R k)).toAlgebra
  let _ : IsScalarTower R k B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : T →ₐ[R] B := { g.toRingHom with commutes' := h }
  refine ⟨AlgHom.liftEquiv R k T B j, AlgHom.ext fun t => ?_⟩
  rw [restrict_apply, AlgHom.liftEquiv_tmul, one_smul]
  rfl

end RoundTwo.DIncidence
