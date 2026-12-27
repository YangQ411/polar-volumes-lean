import Wach.R13_WEIGHTS
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace Wach
open Module LinearMap
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

def pairs (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun u i := u (i-1) + u i
  map_add' u v := by ext i; simp only [Pi.add_apply]; ring
  map_smul' c u := by ext i; simp [mul_add]

def weights (K : Type*) [Field K] (n : ℕ) [NeZero n] :
    (Fin n → K) →ₗ[K] K × (Fin n → K) where
  toFun := dataWeights
  map_add' u v := by
    ext <;> simp [dataWeights,total,Finset.sum_add_distrib] <;> ring
  map_smul' c u := by
    ext <;> simp [dataWeights,total,← Finset.mul_sum]; ring

def alternating (K : Type*) [Field K] (n : ℕ) : (Fin n → K) →ₗ[K] K where
  toFun u := ∑ i, (-1 : K)^i.val * u i
  map_add' u v := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem pairs_apply (u : Fin n → K) (i : Fin n) : pairs K n u i = u (i-1) + u i := rfl

theorem pairs_total (u : Fin n → K) : total (pairs K n u) = 2 * total u := by
  have hp : ∑ i, u (i-1) = ∑ i, u i := Equiv.sum_comp (Equiv.subRight (1 : Fin n)) u
  simp only [total, pairs_apply, Finset.sum_add_distrib,hp,two_mul]

open scoped Fin.NatCast in
theorem pair_recur (u v : Fin n → K) (h : pairs K n u = pairs K n v) (j : ℕ) :
    u (j : Fin n) - v (j : Fin n) = (-1 : K)^j * (u 0 - v 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,pow_succ]
    have e := congrFun h ((j : Fin n)+1)
    rw [pairs_apply,pairs_apply,add_sub_cancel_right] at e
    linear_combination e - ih

open scoped Fin.NatCast in
theorem pairs_ker_dim :
    finrank K (ker (pairs K n)) ≤ 1 := by
  let E : ker (pairs K n) →ₗ[K] K :=
    (LinearMap.proj (0 : Fin n)).comp (ker (pairs K n)).subtype
  have hi : Function.Injective E := by
    intro u v h
    change u.val 0 = v.val 0 at h
    apply Subtype.ext
    ext i
    have e := pair_recur u.val v.val (u.property.trans v.property.symm) i.val
    have hc : (i.val : Fin n) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hc,h,sub_self,mul_zero] at e
    exact sub_eq_zero.mp e
  simpa using LinearMap.finrank_le_finrank_of_injective hi

open scoped Fin.NatCast in
theorem pairs_injective [CharZero K] (ho : Odd n) : Function.Injective (pairs K n) := by
  intro u v h
  have e := pair_recur u v h n
  have hc : (n : Fin n) = 0 := Fin.ext (Nat.mod_self n)
  rw [hc,ho.neg_one_pow] at e
  have hz : u 0 - v 0 = 0 := by
    apply (mul_eq_zero.mp (show (2 : K) * (u 0 - v 0) = 0 by linear_combination e)).resolve_left
    norm_num
  ext i
  have eq := pair_recur u v h i.val
  have hi : (i.val : Fin n) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hi,hz,mul_zero] at eq
  exact sub_eq_zero.mp eq

theorem alternating_pairs (he : Even n) (u : Fin n → K) :
    alternating K n (pairs K n u) = 0 := by
  have st (i : Fin n) : (-1 : K)^(i+1 : Fin n).val = - (-1 : K)^i.val := by
    by_cases h : i.val + 1 < n
    · rw [Fin.val_add_one_of_lt' h,pow_succ,mul_neg_one]
    have ee : i.val+1=n := by omega
    have et : (i+1 : Fin n).val = 0 := by
      simp [Fin.val_add,ee]
    rw [et,pow_zero,← mul_neg_one,← pow_succ,ee,he.neg_one_pow]
  have e : ∑ i, (-1 : K)^i.val * u (i-1) = -∑ i, (-1 : K)^i.val * u i := by
    rw [← cycleSum (fun i => (-1 : K)^i.val * u (i-1)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [st, add_sub_cancel_right, neg_mul]
  change ∑ i, (-1 : K)^i.val * pairs K n u i = 0
  simp only [pairs_apply,mul_add,Finset.sum_add_distrib,e,neg_add_cancel]

theorem pairs_even (he : Even n) :
    range (pairs K n) = ker (alternating K n) ∧ finrank K (range (pairs K n)) = n-1 := by
  have hle : range (pairs K n) ≤ ker (alternating K n) := by
    rintro _ ⟨u,rfl⟩
    exact alternating_pairs he u
  have surj : Function.Surjective (alternating K n) := by
    intro y
    refine ⟨fun i => if i = 0 then y else 0, ?_⟩
    simp [alternating]
  have ha := (alternating K n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj] at ha
  have hp := (pairs K n).finrank_range_add_finrank_ker
  have hk := pairs_ker_dim (K:=K) (n:=n)
  simp only [finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at ha hp
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  exact ⟨heq,by rw [heq]; omega⟩

variable [CharZero K]

theorem pair_image (b : Fin n → K) :
    b ∈ range (pairs K n) ↔ (Even n → alternating K n b = 0) := by
  by_cases he : Even n
  · rw [(pairs_even he).1,mem_ker]
    exact ⟨fun h _ => h,fun h => h he⟩
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    exact ⟨fun _ h => (he h).elim, fun _ =>
      (LinearMap.injective_iff_surjective.mp (pairs_injective ho)) b⟩

theorem weight_ker : ker (weights K n) = ker (pairs K n) := by
  ext u
  rw [mem_ker, mem_ker]
  constructor
  · intro h
    change dataWeights u = 0 at h
    have ht : -total u = 0 := congrArg Prod.fst h
    ext i
    change u (i-1) + u i = 0
    have e : -total u + u (i-1) + u i = 0 := congrFun (congrArg Prod.snd h) i
    simpa only [ht,zero_add] using e
  · intro h
    have hg := pairs_total u
    rw [h,show total (0 : Fin n → K) = 0 by simp [total]] at hg
    have ht := (mul_eq_zero.mp hg.symm).resolve_left (by norm_num)
    apply Prod.ext
    · exact neg_eq_zero.mpr ht
    · ext i
      change -total u + u (i-1) + u i = 0
      rw [ht,neg_zero,zero_add]
      exact congrFun h i

theorem weight_rank :
    finrank K (range (weights K n)) = if Even n then n-1 else n := by
  have hw := (weights K n).finrank_range_add_finrank_ker
  rw [weight_ker] at hw
  have hp := (pairs K n).finrank_range_add_finrank_ker
  rw [Nat.add_right_cancel (hw.trans hp.symm)]
  split
  · next e => exact (pairs_even e).2
  · next e =>
      have ho := Nat.not_even_iff_odd.mp e
      rw [LinearMap.finrank_range_of_inj (pairs_injective ho),finrank_pi,Fintype.card_fin]

theorem alternating_constant (he : Even n) (q : K) :
    alternating K n (fun _ => q) = 0 := by
  have e : pairs K n (fun _ => q / 2) = fun _ => q := by
    ext i
    rw [pairs_apply]
    ring
  rw [← e]
  exact alternating_pairs he _

theorem image_weights (q : K) (b : Fin n → K) :
    (∃ u, dataWeights u = (q,b)) ↔
      total b = ((n : K) - 2) * q ∧ (Even n → alternating K n b = 0) := by
  have bridge (u : Fin n → K) :
      dataWeights u = (q,b) ↔ -total u = q ∧ pairs K n u = b - fun _ => q := by
    constructor
    · intro h
      have ht : -total u = q := congrArg Prod.fst h
      refine ⟨ht,?_⟩
      ext i
      have ei : -total u + u (i-1) + u i = b i := congrFun (congrArg Prod.snd h) i
      rw [pairs_apply,Pi.sub_apply,← ei,ht]
      ring
    · rintro ⟨ht,e⟩
      refine Prod.ext ht ?_
      ext i
      change -total u + u (i-1) + u i = b i
      rw [ht,add_assoc,← pairs_apply,e,Pi.sub_apply]
      ring
  have te : total (b - fun _ => q) = total b - (n : K) * q := by
    simp [total,Finset.sum_sub_distrib,nsmul_eq_mul]
  have hi : b - (fun _ => q) ∈ range (pairs K n) ↔ (Even n → alternating K n b = 0) := by
    rw [pair_image]
    constructor <;> intro e he <;> simpa only [map_sub,alternating_constant he,sub_zero] using e he
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨ht,he⟩ := (bridge u).mp hu
    refine ⟨?_,hi.mp ⟨u,he⟩⟩
    have hx := pairs_total u
    rw [he,te] at hx
    linear_combination hx - 2 * ht
  · rintro ⟨hs,ha⟩
    obtain ⟨u,hu⟩ := hi.mpr ha
    refine ⟨u,(bridge u).mpr ⟨?_,hu⟩⟩
    have hx := pairs_total u
    rw [hu,te,hs] at hx
    linear_combination hx / 2
theorem no_polar_multiple (q : K) (hq : q ≠ 0) :
    ¬∃ u : Fin n → K, dataWeights u = (q, fun _ => q) := by
  intro h
  have e := ((image_weights q _).mp h).1
  simp only [total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have hp : (2 : K) * q = 0 := by linear_combination e
  exact mul_ne_zero (by norm_num) hq hp

theorem quad_image (q : K) (b : Fin 4 → K) :
    (∃ u, dataWeights u = (q,b)) ↔ b 0 + b 2 = q ∧ b 1 + b 3 = q := by
  rw [image_weights]
  have he : Even 4 := ⟨2,rfl⟩
  simp only [total, alternating, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four, he,
    forall_const]
  norm_num
  constructor
  · rintro ⟨h,g⟩
    constructor
    · linear_combination (h + g) / 2
    · linear_combination (h - g) / 2
  · rintro ⟨h,g⟩
    constructor
    · linear_combination h + g
    · linear_combination h - g

theorem R13_DATA_IMAGE (K : Type*) [Field K] [CharZero K] (n : ℕ) [NeZero n] :
    (∀ q : K, ∀ b : Fin n → K,
      (∃ u, dataWeights u = (q,b)) ↔
      total b = ((n : K) - 2) * q ∧ (Even n → alternating K n b = 0)) ∧
    finrank K (range (weights K n)) = (if Even n then n-1 else n) ∧
    (∀ q : K, q ≠ 0 → ¬∃ u : Fin n → K, dataWeights u = (q, fun _ => q)) ∧
    finrank K (range (weights K 4)) = 3 ∧
    ∀ q : K, ∀ b : Fin 4 → K,
      (∃ u, dataWeights u = (q,b)) ↔ b 0 + b 2 = q ∧ b 1 + b 3 = q :=
  ⟨image_weights,weight_rank,no_polar_multiple,by rw [weight_rank]; decide,quad_image⟩
end Wach
