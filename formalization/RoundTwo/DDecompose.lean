import RoundTwo.DCRT
import RoundTwo.DPair
import RoundTwo.DNode
import RoundTwo.Affine

/-! # Exact product decomposition of the whole critical algebra -/
noncomputable section
namespace RoundTwo.DPair
open MvPolynomial Gen Finset
variable {n : ℕ} {k : Type} [Field k] {a : Index n → k × k}

theorem cop (ha : General a) : Pairwise (Function.onFun IsCoprime (ideals a)) := by
  intro p q hp
  obtain ⟨r,hr,hs⟩ := (sel n).separate (Ne.symm hp)
  rw [Jets.Selection.pair] at hr hs
  let f := Cyclic.l (a r) ^ DNode.h (i q) (j q)
  have fq : f ∈ ideals a q := by
    apply Ideal.subset_span
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl <;> simp [f,i,j]
  have hf : IsUnit (Ideal.Quotient.mk (ideals a p) f) := by
    apply (DNode.unit ha _ _ (ne p) _).mpr
    unfold f
    rw [map_pow]
    apply pow_ne_zero
    intro h
    have he := (member ha p r).mp h
    rw [← pair p] at he
    exact hs he
  apply Ideal.isCoprime_iff_sup_eq.mpr
  obtain ⟨b,hb⟩ := hf.exists_right_inv
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hg : 1 - f*g ∈ ideals a p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,map_mul,hb,sub_self]
  rw [Ideal.eq_top_iff_one]
  have h₁ : 1 - f*g ∈ ideals a p ⊔ ideals a q := Ideal.mem_sup_left hg
  have h₂ : f*g ∈ ideals a p ⊔ ideals a q := Ideal.mem_sup_right ((ideals a q).mul_mem_right g fq)
  simpa using (ideals a p ⊔ ideals a q).add_mem h₁ h₂

variable [CharZero k]

theorem le (ha : General a) (p : P n) : I a ≤ ideals a p :=
  (DNode.node ha _ _ (ne p)).1

theorem cover (ha : Gen.Boundary a) (x : Fin 2 → AlgebraicClosure k)
    (hi : ∀ f ∈ I a, aeval x f = 0) (hs : aeval x (N a * D a) = 0) :
    ∃ p : P n, ∃ t : MvPolynomial (Fin 2) k, aeval x t ≠ 0 ∧ ∀ f ∈ ideals a p, t*f ∈ I a := by
  have h₀ := hi (F a 0) (Ideal.subset_span (by simp))
  have h₁ := hi (F a 1) (Ideal.subset_span (by simp))
  have hd : aeval x (D a) = 0 := by
    by_contra h
    rw [map_mul] at hs
    exact (mul_ne_zero (ha.singular x h h₀ h₁) h) hs
  obtain ⟨r,s,hrs,hr,ht⟩ := (ha.poles x).mp ⟨hd,h₀,h₁⟩
  let p : P n := ⟨{r,s}, mem_powersetCard.mpr ⟨subset_univ _,by simp [hrs]⟩⟩
  have van (l : Index n) (hl : l ∈ p.val) : aeval x (Cyclic.l (a l)) = 0 := by
    change l ∈ ({r,s} : Finset (Index n)) at hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl <;> assumption
  have hk : ideals a p ≤ RingHom.ker (aeval x) := by
    have he : DNode.h (i p) (j p) ≠ 0 := by unfold DNode.h; split <;> decide
    apply Ideal.span_le.mpr
    have hu := van (i p) (by rw [← pair p]; simp)
    have hv := van (j p) (by rw [← pair p]; simp)
    simp [Set.insert_subset_iff,RingHom.mem_ker,hu,hv,he]
  obtain ⟨t,he,hm⟩ := (DNode.node ha.general _ _ (ne p)).2.1
  refine ⟨p,t,?_,hm⟩
  let u := Ideal.Quotient.liftₐ (ideals a p) (aeval x) (fun f hf => hk hf)
  have he' := (DNode.unit ha.general _ _ (ne p) t).mpr
    (he _ (DNode.left ha.general _ _ (ne p)) (DNode.right ha.general _ _ (ne p)))
  exact (he'.map u).ne_zero

theorem decomposition (ha : Gen.Boundary a) :
    Nonempty (A a ≃ₐ[k] ((∀ p, MvPolynomial (Fin 2) k ⧸ ideals a p) × Valid a)) ∧
    Module.Finite k (Valid a) ∧
    Module.finrank k (A a) = Loss.J₀ (n+3) + Module.finrank k (Valid a) := by
  have := (Affine.total ha).1
  have hfin : ∀ p : P n, Module.Finite k (MvPolynomial (Fin 2) k ⧸ ideals a p) :=
    fun p => (DNode.node ha.general _ _ (ne p)).2.2.1
  have h := DCRT.split (I a) (N a * D a) (ideals a) (le ha.general)
    (cop ha.general) (kill a) (cover ha)
  obtain ⟨hf,hd⟩ := DCRT.length _ _ _ _ h
  refine ⟨⟨AlgEquiv.ofBijective _ h⟩,hf,?_⟩
  rw [hd,← sum_lengths]
  exact congrArg (· + Module.finrank k (Valid a)) (sum_congr rfl
    (fun p _ => (DNode.node ha.general _ _ (ne p)).2.2.2))

end RoundTwo.DPair
