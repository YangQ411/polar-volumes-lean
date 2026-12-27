import Mathlib.Analysis.Complex.Polynomial.Basic
import RoundTwo.DExact
import RoundTwo.DIncidencePoints
import RoundTwo.DReal
import RoundTwo.DGeometric
import RoundTwo.DSpread
import Results.IncidenceFiber

noncomputable section
namespace RoundTwo.Fiber
open Gen PolarVolumes.Incidence
open scoped TensorProduct RoundTwo.DIncidence

def Generic (n : ℕ) : Prop :=
  let Ω := AlgebraicClosure (K n)
  IsReduced (Ω ⊗[K n] Valid (rows n)) ∧
  Nonempty ((Ω ⊗[K n] Valid (rows n)) ≃ₐ[Ω] (Fin (budget (n+3)) → Ω)) ∧
  Nonempty (Fin (budget (n+3)) ≃ {x : Ω × Ω //
    Clearing.localized (σ n) (Cyclic.specialize (rows n) (algebraMap (K n) Ω)) 0 x})

def Good {n : ℕ} (a : Index n → ℂ × ℂ) : Prop :=
  Module.Finite ℂ (Valid a) ∧ Module.finrank ℂ (Valid a) = budget (n+3) ∧
  IsReduced (Valid a) ∧ Nonempty (Valid a ≃ₐ[ℂ] (Fin (budget (n+3)) → ℂ)) ∧
  Nonempty (Fin (budget (n+3)) ≃ {x : ℂ × ℂ // Clearing.localized (σ n) a 0 x})

theorem good_of_split {n : ℕ} (a : Index n → ℂ × ℂ)
    (e : Valid a ≃ₐ[ℂ] (Fin (budget (n+3)) → ℂ)) : Good a := by
  refine ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    ?_,isReduced_of_injective e e.injective,⟨e⟩,DGeometric.specialized a ⟨e⟩⟩
  rw [e.toLinearEquiv.finrank_eq,Module.finrank_pi,Fintype.card_fin]

set_option maxHeartbeats 1500000 in
theorem transfer (n : ℕ)
    (hv : let _ : Algebra (Params n) (Coord (σ n) ℚ) := (projection (σ n)).toRingHom.toAlgebra
          Module.Finite (K n) (Valid (rows n)) ∧
          Module.finrank (K n) (Valid (rows n)) = budget (n+3) ∧
          Nonempty (Valid (rows n) ≃ₐ[K n] (K n ⊗[Params n] Coord (σ n) ℚ)))
    (hs : ∀ a : Index n → ℂ × ℂ,
          let _ : Algebra (Params n) (Coord (σ n) ℚ) := (projection (σ n)).toRingHom.toAlgebra
          let _ : Algebra (Params n) ℂ := (tupleEval ℚ a).toRingHom.toAlgebra
          Nonempty (Valid a ≃ₐ[ℂ] (ℂ ⊗[Params n] Coord (σ n) ℚ))) :
    Generic n ∧ ∃ g : Params n, g ≠ 0 ∧ Meets g ∧
      ∀ a : Index n → ℂ × ℂ, tupleEval ℚ a g ≠ 0 → Good a := by
  let _ : IsDomain (Coord (σ n) ℚ) := (incidenceIrreducibility n ℚ).1
  let _ : Algebra (Params n) (Coord (σ n) ℚ) := (projection (σ n)).toRingHom.toAlgebra
  obtain ⟨alg,tower,_,bij,_,_,_,geo,g,hg,hfin,het⟩ := incidenceGenericFiniteness n
  obtain ⟨_,hd,⟨u⟩⟩ := hv
  have hr := u.toLinearEquiv.finrank_eq.symm.trans hd
  refine ⟨?_,g,hg,meets hg,?_⟩
  · let Ω := AlgebraicClosure (K n)
    let e := AlgEquiv.ofBijective _ bij
    have he := e.toLinearEquiv.finrank_eq.symm.trans hr
    have h := (geo Ω).2
    rw [he] at h
    obtain ⟨v⟩ := h
    let w := (Algebra.TensorProduct.congr (AlgEquiv.refl : Ω ≃ₐ[Ω] Ω) u).trans v
    exact ⟨isReduced_of_injective w w.injective,⟨w⟩,DGeometric.geometric (rows n) Ω ⟨w⟩⟩
  · intro a ha
    let _ : Algebra (Params n) ℂ := (tupleEval ℚ a).toRingHom.toAlgebra
    have hl : algebraMap (Params n) ℂ g ≠ 0 := ha
    have h := (DSpread.on_open hg hfin het hl).2
    rw [hr] at h
    obtain ⟨v⟩ := h
    obtain ⟨w⟩ := hs a
    exact good_of_split a (w.trans v)

end RoundTwo.Fiber
