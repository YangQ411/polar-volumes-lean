import RoundTwo.RankForms

/-! # Independent ternary coordinates

A trivial common kernel on points suffices, over finite as well as
infinite fields. All polynomial identities from pointwise equality
below are used only in homogeneous degree one.
-/

open MvPolynomial

noncomputable section

namespace RoundTwo.Rank

variable {K : Type*} [Field K]
variable {f : Fin 3 → MvPolynomial (Fin 3) K}

theorem eval_add_linear {p : MvPolynomial (Fin 3) K} (hp : p.IsHomogeneous 1)
    (x y : Fin 3 → K) : eval (x+y) p = eval x p + eval y p := by
  change p ∈ homogeneousSubmodule (Fin 3) K 1 at hp
  rw [homogeneousSubmodule_one_eq_span_X] at hp
  induction hp using Submodule.span_induction with
  | mem p h => obtain ⟨i, rfl⟩ := h; simp
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, hp, hq, map_add, map_add, add_add_add_comm]
  | smul a p _ hp =>
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, hp, mul_add]

/-- Evaluating the three linear forms defines an endomorphism of the point space. -/
def onPoints (hf : ∀ i, (f i).IsHomogeneous 1) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) where
  toFun x i := eval x (f i)
  map_add' x y := funext fun i => eval_add_linear (hf i) x y
  map_smul' c x := by
    funext i
    change eval (c • x) (f i) = c * eval x (f i)
    simpa using (hf i).eval_smul c x

theorem substitution_injective (hf : ∀ i, (f i).IsHomogeneous 1)
    (hn : ∀ x : Fin 3 → K, (∀ i, eval x (f i) = 0) → x = 0) :
    Function.Injective (substitution hf 1) := by
  have surj : Function.Surjective (onPoints hf) := by
    apply LinearMap.injective_iff_surjective.mp
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx => hn x (congrFun hx)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h : aeval f p.val = (0 : MvPolynomial (Fin 3) K) := congrArg Subtype.val hp
  have h1 : p.val.IsHomogeneous 1 := p.property
  apply Subtype.ext
  apply h1.eq_zero_of_forall_eval_eq_zero_of_le_card
  · intro y
    obtain ⟨x, rfl⟩ := surj y
    have e := congrArg (aeval (R := K) x) h
    rw [comp_aeval_apply, map_zero] at e
    exact e
  · rw [Nat.cast_one, Cardinal.one_le_iff_ne_zero]
    exact Cardinal.mk_ne_zero K

/-- A system of three homogeneous linear coordinates with no common
nonzero point induces an automorphism of the polynomial algebra. -/
theorem coordinates (hf : ∀ i, (f i).IsHomogeneous 1)
    (hn : ∀ x : Fin 3 → K, (∀ i, eval x (f i) = 0) → x = 0) :
    ∃ e : MvPolynomial (Fin 3) K ≃ₐ[K] MvPolynomial (Fin 3) K, ∀ i, e (X i) = f i := by
  have hi := substitution_injective hf hn
  have hs := LinearMap.injective_iff_surjective.mp hi
  choose g hg using fun i : Fin 3 => hs ⟨X i, isHomogeneous_X K i⟩
  let b := fun i => (g i).val
  have hb : ∀ i, (b i).IsHomogeneous 1 := fun i => (g i).property
  have fg : (aeval f).comp (aeval b) = AlgHom.id K (MvPolynomial (Fin 3) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X]
    exact congrArg Subtype.val (hg i)
  have gf : (aeval b).comp (aeval f) = AlgHom.id K (MvPolynomial (Fin 3) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    have he : substitution hb 1 ⟨f i, hf i⟩ = ⟨X i, isHomogeneous_X K i⟩ := by
      apply hi
      apply Subtype.ext
      change (aeval f).comp (aeval b) (f i) = aeval f (X i)
      rw [fg, AlgHom.id_apply, aeval_X]
    exact congrArg Subtype.val he
  exact ⟨AlgEquiv.ofAlgHom (aeval f) (aeval b) fg gf, fun i => aeval_X _ i⟩

end RoundTwo.Rank
