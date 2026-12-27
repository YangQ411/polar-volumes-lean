import Wach.R13_WEIGHTS

/-! Covariance on the valid domain. The two permutations track the different
actions on vertices and facets under reversal. -/
noncomputable section
namespace Wach
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

def Labelled (v f : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, (f i = v i ∧ f (i+1) = v i + 1) ∨ (f i = v i + 1 ∧ f (i+1) = v i)

namespace Frame

variable (P Q : Frame K n) (v f : Equiv.Perm (Fin n)) (r : Fin n → K) (t : K)

omit [NeZero n] in
theorem D_change (x y : Pt K) (hs : ∀ i, Q.slack y i = r i * P.slack x (f i)) :
    Q.D y = (∏ i, r i) * P.D x := by
  unfold D
  simp_rw [hs]
  rw [Finset.prod_mul_distrib, Equiv.prod_comp f (P.slack x)]

theorem ai_fact (hn : 3 ≤ n) (x : Pt K) (i : Fin n) :
    P.Ai x i * (P.slack x i * P.slack x (i+1)) = P.k i * P.D x := by
  rw [Ai, mul_assoc, mul_comm (P.slack x i), ← mul_assoc _ (P.slack x (i+1)),
      (P.twoOmissions hn x i).1]
  congr 1
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)

theorem Ai_change (hn : 3 ≤ n) (x y : Pt K) (h : P.Valid x)
    (hl : Labelled v f) (hr : ∀ i, r i ≠ 0)
    (hs : ∀ i, Q.slack y i = r i * P.slack x (f i))
    (hk : ∀ i, Q.k i = t * r i * r (i+1) * P.k (v i)) (i : Fin n) :
    Q.Ai y i = t * (∏ j, r j) * P.Ai x (v i) := by
  have hz (j : Fin n) : Q.slack y j ≠ 0 := by
    rw [hs]; exact mul_ne_zero (hr j) (h.1 _)
  have he : P.slack x (f i) * P.slack x (f (i+1)) =
      P.slack x (v i) * P.slack x (v i + 1) := by
    rcases hl i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    exact mul_comm _ _
  apply mul_right_cancel₀ (mul_ne_zero (hz i) (hz (i+1)))
  rw [Q.ai_fact hn, P.D_change Q f r x y hs, hk, hs, hs]
  calc
    _ = t * (∏ j, r j) * (r i * r (i+1)) * (P.k (v i) * P.D x) := by ring
    _ = _ := by rw [← P.ai_fact hn, ← he]; ring

theorem dA_ratio (hn : 3 ≤ n) (hk : ∀ i, P.k i ≠ 0) (x d : Pt K) (h : P.Valid x) :
    P.dA x d / P.A x =
      ∑ i, P.prob x i * (total (P.dg x d) - P.dg x d i - P.dg x d (i+1)) := by
  rw [P.dA_sum,total, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← P.dlog_Ai hn hk x d h i, prob]
  have := P.Ai_ne hk h i
  field_simp

theorem transport (hn : 3 ≤ n) (x y d e : Pt K) (h : P.Valid x)
    (hl : Labelled v f) (hr : ∀ i, r i ≠ 0) (ht : t ≠ 0) (hp : ∀ i, P.k i ≠ 0)
    (hs : ∀ i, Q.slack y i = r i * P.slack x (f i))
    (hd : ∀ i, dot (Q.w i) e = r i * dot (P.w (f i)) d)
    (hk : ∀ i, Q.k i = t * r i * r (i+1) * P.k (v i)) :
    Q.Valid y ∧ Q.D y = (∏ i, r i) * P.D x ∧ Q.A y = t * (∏ i, r i) * P.A x ∧
    (∀ i, Q.Ai y i = t * (∏ j, r j) * P.Ai x (v i)) ∧
    (∀ i, Q.prob y i = P.prob x (v i)) ∧
    (∀ q b, Q.weighted (q,b ∘ f) y e = P.weighted (q,b) x d) ∧
    ∀ u, score (u ∘ v) (Q.prob y) (Q.dp y e) = score u (P.prob x) (P.dp x d) := by
  have ha := P.Ai_change Q v f r t hn x y h hl hr hs hk
  have hA : Q.A y = t * (∏ j, r j) * P.A x := by
    unfold A
    simp_rw [ha]
    rw [← Finset.mul_sum,Equiv.sum_comp v (P.Ai x)]
  have hq : ∀ i, Q.k i ≠ 0 := fun i => by
    rw [hk]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ht (hr i)) (hr _)) (hp _)
  have hnz : t * (∏ i, r i) ≠ 0 := mul_ne_zero ht (Finset.prod_ne_zero_iff.mpr fun i _ => hr i)
  have hy : Q.Valid y := ⟨fun i => by rw [hs]; exact mul_ne_zero (hr _) (h.1 _),
    by rw [hA]; exact mul_ne_zero hnz h.2⟩
  have hprob : ∀ i, Q.prob y i = P.prob x (v i) := by
    intro i
    rw [prob,prob,hA,ha,mul_div_mul_left _ _ hnz]
  have hg : ∀ i, Q.dg y e i = P.dg x d (f i) := by
    intro i
    rw [dg,dg,hs,hd,mul_div_mul_left _ _ (hr i)]
  have ht' : total (Q.dg y e) = total (P.dg x d) := by
    unfold total
    simp_rw [hg]
    exact Equiv.sum_comp f _
  have hpair (i : Fin n) :
      total (Q.dg y e) - Q.dg y e i - Q.dg y e (i+1) =
      total (P.dg x d) - P.dg x d (v i) - P.dg x d (v i + 1) := by
    rw [ht',hg,hg]
    rcases hl i with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    ring
  have hdA : Q.dA y e / Q.A y = P.dA x d / P.A x := by
    rw [Q.dA_ratio hn hq y e hy,P.dA_ratio hn hp x d h]
    simp_rw [hpair,hprob]
    exact Equiv.sum_comp v (fun i => P.prob x i *
      (total (P.dg x d) - P.dg x d i - P.dg x d (i+1)))
  refine ⟨hy,P.D_change Q f r x y hs,hA,ha,hprob,?_,?_⟩
  · intro q b
    simp only [weighted,hdA,hg,Function.comp_apply]
    rw [Equiv.sum_comp f (fun i => b i * P.dg x d i)]
  · intro u
    have htU : total (u ∘ v) = total u := Equiv.sum_comp v _
    change score _ (normalized (Q.Ai y)) (normalizedDot (Q.Ai y) (Q.dAi y e)) =
      score _ (normalized (P.Ai x)) (normalizedDot (P.Ai x) (P.dAi x d))
    rw [score_normalize _ _ _ (Q.Ai_ne hq hy) hy.2,score_normalize _ _ _ (P.Ai_ne hp h) h.2]
    unfold homogeneousScore score
    rw [← Q.dA_sum, ← P.dA_sum, htU]
    change _ - _ * (Q.dA y e / Q.A y) = _ - _ * (P.dA x d / P.A x)
    rw [hdA]
    simp_rw [Q.dlog_Ai hn hq y e hy, P.dlog_Ai hn hp x d h,hpair]
    exact congrArg (fun z => z - total u * (P.dA x d / P.A x))
      (Equiv.sum_comp v fun i => u i *
        (total (P.dg x d) - P.dg x d i - P.dg x d (i+1)))

end Frame
end Wach
