import Wach.R13_PRECISION
import Wach.Scores

noncomputable section
namespace Wach
open TrivSqZeroExt
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

def dlog (x : DualNumber K) := snd x / fst x

omit [NeZero n] in
private theorem logprod (s : Finset (Fin n)) (f : Fin n → DualNumber K)
    (h : ∀ i, fst (f i) ≠ 0) :
    dlog (∏ i ∈ s, f i) = ∑ i ∈ s, dlog (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [dlog]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]
    have hn : fst (∏ i ∈ s, f i) ≠ 0 := by
      change (fstHom K K K) _ ≠ 0
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => h i
    unfold dlog
    rw [fst_mul, DualNumber.snd_mul]
    have := h a
    field_simp
    ring

theorem weight_sum (u g : Fin n → K) :
    ∑ i, u i * (total g - g i - g (i+1)) = -∑ i, (dataWeights u).2 i * g i := by
  have a : ∑ i, u i * g (i+1) = ∑ i, u (i-1) * g i := by
    have hc : ∀ i : Fin n, i+1-1=i := fun i => add_sub_cancel_right i 1
    refine Eq.trans ?_ (cycleSum (fun i => u (i-1) * g i))
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun t => u t * g (i+1)) (hc i).symm
  simp only [dataWeights, mul_sub,add_mul,neg_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, a]
  unfold total
  ring

namespace Frame
variable (P : Frame K n)

def dg (x d : Pt K) (i : Fin n) := dot (P.w i) d / P.slack x i

def weighted (w : K × (Fin n → K)) (x d : Pt K) :=
  w.1 * (P.dA x d / P.A x) - ∑ i, w.2 i * P.dg x d i

def cleared (w : K × (Fin n → K)) (x d : Pt K) :=
  w.1 * P.D x * P.dA x d - P.A x * ∑ i, w.2 i * P.omitD x i * dot (P.w i) d

theorem dlog_prod (x d : Pt K) (h : P.Valid x) (s : Finset (Fin n)) :
    dlog (∏ i ∈ s, P.dual.slack (jet x d) i) = ∑ i ∈ s, P.dg x d i := by
  rw [logprod s (P.dual.slack (jet x d)) (fun i => h.1 i)]
  simp only [P.dual_slack, dlog, fst_mk,snd_mk,dg]

theorem dlog_Ai (hn : 3 ≤ n) (hk : ∀ i, P.k i ≠ 0) (x d : Pt K) (h : P.Valid x) (i : Fin n) :
    P.dAi x d i / P.Ai x i = total (P.dg x d) - P.dg x d i - P.dg x d (i+1) := by
  rw [← P.dual_Ai x d i]
  change dlog (P.dual.Ai (jet x d) i) = _
  have hc : ∀ (z : DualNumber K), dlog (inl (P.k i) * z) = dlog z := by
    intro z
    rw [dlog,dlog,DualNumber.snd_mul,fst_mul,snd_inl,fst_inl,zero_mul,add_zero]
    exact mul_div_mul_left _ _ (hk i)
  rw [Ai,P.dual_k,hc,P.dlog_prod x d h]
  unfold others total
  have hi : i+1 ∈ Finset.univ.erase i := by simp [step_ne hn i]
  rw [Finset.sum_erase_eq_sub hi, Finset.sum_erase_eq_sub (Finset.mem_univ i)]

theorem pullback (hn : 3 ≤ n) (hk : ∀ i, P.k i ≠ 0) (u : Fin n → K)
    (x d : Pt K) (h : P.Valid x) :
    score u (P.prob x) (P.dp x d) = P.weighted (dataWeights u) x d := by
  change score u (normalized (P.Ai x)) (normalizedDot (P.Ai x) (P.dAi x d)) = _
  rw [score_normalize _ _ _ (P.Ai_ne hk h) h.2,homogeneousScore,score]
  simp_rw [P.dlog_Ai hn hk x d h]
  rw [weight_sum, weighted,P.dA_sum]
  change _ - _ * (_ / P.A x) = -total u * _ - _
  ring

theorem clear_log (w : K × (Fin n → K)) (x d : Pt K) (h : P.Valid x) :
    P.cleared w x d = P.A x * P.D x * P.weighted w x d := by
  have hd (i : Fin n) : P.D x * P.dg x d i = P.omitD x i * dot (P.w i) d := by
    have hl := h.1 i
    have he : P.omitD x i * P.slack x i = P.D x :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    rw [dg,← he]
    field_simp
  have hs : P.D x * (∑ i, w.2 i * P.dg x d i) =
      ∑ i, w.2 i * P.omitD x i * dot (P.w i) d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,hd,mul_assoc]
  rw [cleared, ← hs, weighted]
  have := h.2
  field_simp

theorem polar_score (x d : Pt K) (h : P.Valid x) (c : K) (hc : c ≠ 0) :
    quotientDot (c * P.A x) (P.D x) (c * P.dA x d) (P.dD x d) /
      (c * P.A x / P.D x) = P.weighted (1, fun _ => 1) x d := by
  have hd : P.dD x d / P.D x = ∑ i, P.dg x d i := by
    rw [dD,D,D,← P.dual_prod x d Finset.univ]
    exact P.dlog_prod x d h Finset.univ
  have hz := (P.valid_iff x).mp h
  have := right_ne_zero_of_mul hz
  have := h.2
  simp only [weighted,one_mul,← hd,quotientDot]
  field_simp

end Frame

theorem R13_WEIGHTS [CharZero K] (P : Frame K n) (hn : 3 ≤ n) (hk : ∀ i, P.k i ≠ 0)
    (x : Pt K) (h : P.Valid x) :
    (∀ u d, score u (P.prob x) (P.dp x d) = P.weighted (dataWeights u) x d) ∧
    (∀ c : K, c ≠ 0 → ∀ d, quotientDot (c * P.A x) (P.D x)
      (c * P.dA x d) (P.dD x d) / (c * P.A x / P.D x) =
      P.weighted (1, fun _ => 1) x d) ∧
    ∀ w d, P.cleared w x d / 2 = P.A x / 2 * P.D x * P.weighted w x d ∧
      (P.cleared w x d / 2 = 0 ↔ P.weighted w x d = 0) := by
  refine ⟨fun u d => P.pullback hn hk u x d h, fun c hc d => P.polar_score x d h c hc,
    fun w d => ?_⟩
  rw [P.clear_log w x d h]
  constructor
  · ring
  · simp [(P.valid_iff x).mp h]
end Wach
