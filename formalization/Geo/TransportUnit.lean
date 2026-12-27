import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith

noncomputable section
namespace Geo.Transport
open Module
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 10000

abbrev Model := EuclideanSpace ℂ (Fin 3)

/-- Construct a real isomorphism adapted to the original metric and complex
structure. Working algebraically avoids any change to the chart topology. -/
theorem unitaryFrame {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (dim : finrank ℝ U = 6) (G : U →ₗ[ℝ] U →ₗ[ℝ] ℝ) (J : U →ₗ[ℝ] U)
    (sym : ∀ x y, G x y = G y x) (pos : ∀ x : U, x ≠ 0 → 0 < G x x)
    (sq : ∀ x, J (J x) = -x) (iso : ∀ x y, G (J x) (J y) = G x y) :
    ∃ A : U ≃ₗ[ℝ] Model, (∀ x y, (inner ℂ (A x) (A y)).re = G x y) ∧
      ∀ x, A (J x) = Complex.I • A x := by
  have skew (x y) : G (J x) y = -G x (J y) := by
    have h := iso (J x) y
    rw [sq,map_neg,LinearMap.neg_apply] at h
    exact h.symm
  have j2 : (J : Module.End ℝ U) * J = -1 := LinearMap.ext sq
  let L := Complex.liftAux J j2
  letI : Module ℂ U := Module.compHom U L.toRingHom
  have act (c : ℂ) (x : U) : c • x = c.re • x + c.im • J x := by rfl
  haveI : IsScalarTower ℝ ℂ U := ⟨by
    intro t c x
    rw [act,act,Complex.real_smul,Complex.mul_re,Complex.mul_im]
    simp [smul_add,smul_smul]⟩
  haveI : FiniteDimensional ℂ U := Module.Finite.of_restrictScalars_finite ℝ ℂ U
  let C : InnerProductSpace.Core ℂ U :=
    { inner := fun x y => ⟨G x y,G (J x) y⟩
      conj_inner_symm := by
        intro x y
        apply Complex.ext
        · exact sym y x
        · change -G (J y) x = G (J x) y
          rw [skew y x,neg_neg,sym]
      re_inner_nonneg := by
        intro x
        change 0 ≤ G x x
        by_cases hx : x = 0
        · simp [hx]
        · exact (pos x hx).le
      add_left := by
        intro x y z
        apply Complex.ext <;> simp
      smul_left := by
        intro x y c
        rw [act]
        apply Complex.ext <;> simp [sq] <;> ring
      definite := by
        intro x h
        by_contra hn
        exact (pos x hn).ne' (congrArg Complex.re h) }
  letI : NormedAddCommGroup U := C.toNormedAddCommGroup
  letI : InnerProductSpace ℂ U := InnerProductSpace.ofCore C.toCore
  have hd : finrank ℂ U = 3 := by
    rw [← Module.finrank_mul_finrank ℝ ℂ U,Complex.finrank_real_complex] at dim
    omega
  let A := ((stdOrthonormalBasis ℂ U).reindex (finCongr hd)).repr
  refine ⟨A.toLinearEquiv.restrictScalars ℝ,?_,?_⟩
  · intro x y
    change (inner ℂ (A x) (A y)).re = G x y
    rw [A.inner_map_map]
    rfl
  · intro x
    change A (J x) = Complex.I • A x
    rw [← map_smul,act]
    simp

end Geo.Transport
#print axioms Geo.Transport.unitaryFrame
