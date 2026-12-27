import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Basic

namespace PolarVolumes.Toric
noncomputable section
open Polynomial

variable (R : Type) [CommRing R]

theorem smoothPolynomial : Algebra.Smooth R (Polynomial R) := by
  constructor <;> infer_instance

theorem smoothLaurent : Algebra.Smooth R (AddMonoidAlgebra R ℤ) := by
  let _ := smoothPolynomial R
  let _ : Algebra.Smooth (Polynomial R) (LaurentPolynomial R) :=
    Algebra.Smooth.of_isLocalization_Away (X : Polynomial R)
  let _ : IsScalarTower R (Polynomial R) (LaurentPolynomial R) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := Polynomial R) (A := LaurentPolynomial R)
      fun r => by
        change algebraMap R (LaurentPolynomial R) r = Polynomial.toLaurent (Polynomial.C r)
        rw [Polynomial.toLaurent_C,LaurentPolynomial.C_eq_algebraMap]
  exact Algebra.Smooth.comp R (Polynomial R) (LaurentPolynomial R)

/-- Currying realizes the first nonnegative exponent as a polynomial variable. -/
theorem smoothNatProd (M : Type) [AddCommMonoid M] [Algebra.Smooth R (AddMonoidAlgebra R M)] :
    Algebra.Smooth R (AddMonoidAlgebra R (ℕ × M)) := by
  let A := AddMonoidAlgebra R M
  let _ := smoothPolynomial A
  let _ := Algebra.Smooth.comp R A (Polynomial A)
  exact Algebra.Smooth.of_equiv
    (show Polynomial A ≃ₐ[R] AddMonoidAlgebra R (ℕ × M) from
      (AddMonoidAlgebra.curryAlgEquiv R).symm)

/-- The coordinate algebra of two affine directions and one invertible direction. -/
theorem smoothChartOver : Algebra.Smooth R (AddMonoidAlgebra R (ℕ × ℕ × ℤ)) := by
  let _ := smoothLaurent R
  let _ := smoothNatProd R ℤ
  exact smoothNatProd R (ℕ × ℤ)

theorem smoothProperFaceChart : Algebra.Smooth ℂ (AddMonoidAlgebra ℂ (ℕ × ℕ × ℤ)) :=
  smoothChartOver ℂ
end
end PolarVolumes.Toric
