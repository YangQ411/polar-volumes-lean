import Wach.Transport

noncomputable section
namespace Wach.Frame
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (P Q : Frame K n) (v f : Equiv.Perm (Fin n)) (r : Fin n → K) (t : K)

/-- Reindex the two omitted facets before multiplying. No division by a slack. -/
theorem Ai_change_all (hn : 3 ≤ n) (x y : Pt K) (hl : Labelled v f)
    (hs : ∀ i, Q.slack y i = r i * P.slack x (f i))
    (hk : ∀ i, Q.k i = t * r i * r (i+1) * P.k (v i)) (i : Fin n) :
    Q.Ai y i = t * (∏ j, r j) * P.Ai x (v i) := by
  have he : (∏ j ∈ others i, P.slack x (f j)) =
      ∏ j ∈ others (v i), P.slack x j := by
    apply Finset.prod_equiv f _ (fun _ _ => rfl)
    intro j
    rcases hl i with ⟨a,b⟩|⟨a,b⟩
    · simp only [others,Finset.mem_erase]
      rw [← b,← a]
      simp
    · simp only [others,Finset.mem_erase]
      rw [← a,← b]
      simp [and_comm]
  have hr : (∏ j ∈ others i, r j) * r (i+1) * r i = ∏ j, r j := by
    unfold others
    rw [Finset.prod_erase_mul _ r (show i+1 ∈ Finset.univ.erase i by simp [step_ne hn i]),
      Finset.prod_erase_mul _ r (Finset.mem_univ i)]
  simp only [Ai,hk,hs,Finset.prod_mul_distrib,he,← hr]
  ring

theorem all_covariance (hn : 3 ≤ n) (x y : Pt K) (hl : Labelled v f)
    (hr : ∀ i, r i ≠ 0) (ht : t ≠ 0)
    (hs : ∀ i, Q.slack y i = r i * P.slack x (f i))
    (hk : ∀ i, Q.k i = t * r i * r (i+1) * P.k (v i)) :
    Q.D y = (∏ i, r i) * P.D x ∧
    Q.A y = t * (∏ i, r i) * P.A x ∧
    (∀ i, Q.Ai y i = t * (∏ j, r j) * P.Ai x (v i)) ∧
    (Q.Valid y ↔ P.Valid x) := by
  have hi := P.Ai_change_all Q v f r t hn x y hl hs hk
  have hD := P.D_change Q f r x y hs
  have hA : Q.A y = t * (∏ j, r j) * P.A x := by
    unfold A
    simp_rw [hi]
    rw [← Finset.mul_sum,Equiv.sum_comp v (P.Ai x)]
  have hR : (∏ i, r i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hr i
  refine ⟨hD,hA,hi,?_⟩
  rw [Q.valid_iff,P.valid_iff,hD,hA]
  simp [ht,hR]

end Wach.Frame
