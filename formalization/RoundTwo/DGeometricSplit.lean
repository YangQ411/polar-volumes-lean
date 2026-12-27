import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section
namespace RoundTwo.DGeometric
open scoped TensorProduct

/-- The field-valued points of a finite product of copies of the base field
are exactly the coordinate projections. The empty product is allowed. -/
theorem projections (m : ℕ) (k : Type) [Field k] :
    Function.Bijective (Pi.evalAlgHom k (fun _ : Fin m => k)) := by
  let e : Fin m → Fin m → k := fun i j => if i = j then 1 else 0
  constructor
  · intro i j h
    by_contra ne
    have h' : e i i = e i j := DFunLike.congr_fun h (e i)
    simp [e,ne] at h'
  · intro f
    have hs : ∑ i, e i = 1 := by
      funext j
      simp [Finset.sum_apply,e]
    have h : ∃ i, f (e i) ≠ 0 := by
      by_contra! h
      have hu := congrArg f hs
      simp [map_sum,h] at hu
    obtain ⟨i,hi⟩ := h
    refine ⟨i,?_⟩
    apply AlgHom.ext
    intro x
    change x i = f x
    have he : x i • e i = x * e i := by
      funext j
      by_cases h : i = j
      · subst j; simp [e]
      · simp [e,h]
    apply mul_right_cancel₀ hi
    simpa only [map_smul,smul_eq_mul,map_mul] using congrArg f he

theorem split_points {m : ℕ} {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (h : Nonempty (A ≃ₐ[k] (Fin m → k))) : Nonempty (Fin m ≃ (A →ₐ[k] k)) := by
  obtain ⟨e⟩ := h
  exact ⟨(Equiv.ofBijective _ (projections m k)).trans
    (AlgEquiv.arrowCongr e.symm AlgEquiv.refl)⟩

theorem base_changed_points {m : ℕ} {k A Ω : Type} [Field k] [CommRing A]
    [Algebra k A] [Field Ω] [Algebra k Ω]
    (h : Nonempty ((Ω ⊗[k] A) ≃ₐ[Ω] (Fin m → Ω))) :
    Nonempty (Fin m ≃ (A →ₐ[k] Ω)) := by
  obtain ⟨e⟩ := split_points h
  exact ⟨e.trans (AlgHom.liftEquiv k Ω A Ω).symm⟩

end RoundTwo.DGeometric
