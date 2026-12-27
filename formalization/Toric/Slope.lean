import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination

/-! Primitive elements with prescribed integral directions. -/
noncomputable section
open IntermediateField
namespace Toric

/-- With one embedding fixed, every other embedding can agree on the value
of at most one member of the pencil. No independence assumption on x,y. -/
theorem badSlopes (x y : ℝ) (K : IntermediateField ℚ ℝ)
    (hK : K = IntermediateField.adjoin ℚ {x,y}) (hfin : FiniteDimensional ℚ K) :
    ∃ bad : Finset ℕ, bad.card ≤ Module.finrank ℚ K - 1 ∧
      ∀ t : ℕ, t ∉ bad → ℚ⟮y - t*x⟯ = K := by
  classical
  let a : K := ⟨x, hK.ge (subset_adjoin ℚ {x,y} (by simp))⟩
  let b : K := ⟨y, hK.ge (subset_adjoin ℚ {x,y} (by simp))⟩
  let z (t : ℕ) := b - t*a
  let A := AlgebraicClosure ℝ
  let φ : K →ₐ[ℚ] A := (IsScalarTower.toAlgHom ℚ ℝ A).comp K.val
  have uniq (ψ : K →ₐ[ℚ] A) (h : φ ≠ ψ) (s t : ℕ)
      (hs : φ (z s) = ψ (z s)) (ht : φ (z t) = ψ (z t)) : s = t := by
    by_contra hst
    simp only [z, map_sub, map_mul, map_natCast] at hs ht
    have hp : ((s : A) - t) * (φ a - ψ a) = 0 := by
      linear_combination ht - hs
    have hn : (s : A) ≠ t := by exact_mod_cast hst
    have ha := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hn))
    rw [ha] at hs
    have hb : φ b = ψ b := by linear_combination hs
    apply h
    apply algHom_ext_of_eq_adjoin ℚ hK
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact ha
    · exact hb
  let badFor (ψ : K →ₐ[ℚ] A) : ℕ :=
    if e : ∃ t, φ (z t) = ψ (z t) then e.choose else 0
  let others := (Finset.univ : Finset (K →ₐ[ℚ] A)).erase φ
  refine ⟨others.image badFor, Finset.card_image_le.trans ?_, ?_⟩
  · unfold others
    rw [Finset.card_erase_of_mem (Finset.mem_univ φ),
        Finset.card_univ, AlgHom.card]
  intro t ht
  have hz : ℚ⟮z t⟯ = ⊤ := by
    apply (Field.primitive_element_iff_algHom_eq_of_eval ℚ A
      (fun _ ↦ IsAlgClosed.splits _) (z t) φ).mpr
    intro ψ he
    by_contra hn
    have ex : ∃ s, φ (z s) = ψ (z s) := ⟨t, he⟩
    apply ht
    refine Finset.mem_image.mpr ⟨ψ, Finset.mem_erase.mpr ⟨Ne.symm hn, Finset.mem_univ _⟩, ?_⟩
    unfold badFor
    rw [dite_eq_left ex]
    exact uniq ψ hn _ _ ex.choose_spec he
  have hl : (ℚ⟮z t⟯).map K.val = K := by
    rw [hz, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  rw [adjoin_map, Set.image_singleton] at hl
  change ℚ⟮K.val (b - t*a)⟯ = K at hl
  rw [map_sub, map_mul, map_natCast] at hl
  exact hl

/-- Select h positive good directions at once, uniformly in the degree bound D. -/
theorem goodSlopes (x y : ℝ) (K : IntermediateField ℚ ℝ)
    (hK : K = IntermediateField.adjoin ℚ {x,y}) (hfin : FiniteDimensional ℚ K)
    (D h : ℕ) (hd : Module.finrank ℚ K ≤ D) :
    ∃ s : Finset ℕ, s.card = h ∧ ∀ t ∈ s, 1 ≤ t ∧ t ≤ D+h ∧ ℚ⟮y - t*x⟯ = K := by
  obtain ⟨bad, hc, hg⟩ := badSlopes x y K hK hfin
  have hs : h ≤ ((Finset.Icc 1 (D+h)) \ bad).card := by
    apply le_trans _ (Finset.le_card_sdiff bad _)
    rw [Nat.card_Icc]
    omega
  obtain ⟨s, sub, card⟩ := Finset.exists_subset_card_eq hs
  refine ⟨s, card, ?_⟩
  intro t ht
  obtain ⟨hr, hn⟩ := Finset.mem_sdiff.mp (sub ht)
  exact ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2, hg t hn⟩

end Toric
