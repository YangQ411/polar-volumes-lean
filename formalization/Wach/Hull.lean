import Wach.Core
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-! Recover the actual convex hull from the labelled supporting rows.
The strict-domain argument uses reciprocal weights and precedes dual-number precision. -/
noncomputable section
namespace Wach.Frame
open Set Filter Topology
variable {n : ℕ} [NeZero n] (P : Frame ℝ n)

private theorem hull_step_ne (hn : 3 ≤ n) (i : Fin n) : i+1 ≠ i := by
  intro h
  have ho : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have := congrArg Fin.val ho
  simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at this

private theorem mean_inside (h : P.Genuine) : ∃ x, P.Inside x := by
  let u : Fin n → ℝ := fun _ => 1 / n
  have hn : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have hu : total u = 1 := by
    simp [u,total,nsmul_eq_mul,hn.ne']
  refine ⟨P.bary u, ?_⟩
  intro i
  have e : P.slack (P.bary u) i = ∑ j, u j * P.slack (P.v j) i := by
    simp only [slack,bary,dot,mul_add,Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold total at hu
    rw [hu,one_mul]
    simp_rw [mul_left_comm (u _) (P.w i).1, mul_left_comm (u _) (P.w i).2,
      ← Finset.mul_sum]
  rw [e]
  have hp (j : Fin n) : 0 < u j := div_pos zero_lt_one hn
  apply Finset.sum_pos'
  · intro j _
    apply mul_nonneg (hp j).le
    by_cases a : i = j
    · rw [a,(h.incident j).1]
    by_cases b : i = j+1
    · rw [b,(h.incident j).2]
    exact (h.strict j i a b).le
  · have he : i+1+1 ≠ i := by
      intro hi
      rw [add_assoc] at hi
      have ho : (1 + 1 : Fin n) = 0 := add_left_cancel (hi.trans (add_zero i).symm)
      have hn3 := h.size
      have := congrArg Fin.val ho
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega),
        Nat.mod_eq_of_lt (show 2 < n by omega)] at this
    exact ⟨i+1,Finset.mem_univ _,mul_pos (hp (i+1)) (h.strict (i+1) i
      (hull_step_ne h.size i).symm he.symm)⟩


private theorem weighted_hull (h : P.Genuine) {x : Pt ℝ} (hx : P.Inside x) :
    x ∈ convexHull ℝ (range P.v) := by
  let a (i : Fin n) := P.k i / (P.slack x i * P.slack x (i+1))
  let b (i : Fin n) : Pt ℝ :=
    (P.sense * (P.w i).2 / P.slack x i, -P.sense * (P.w i).1 / P.slack x i)
  have relation (i : Fin n) : a i • (P.v i - x) = b i - b (i+1) := by
    have h1 := hx i
    have h2 := hx (i+1)
    obtain ⟨e,f⟩ := h.incident i
    unfold slack dot at e f
    apply Prod.ext
    · change a i * ((P.v i).1 - x.1) = (b i).1 - (b (i+1)).1
      dsimp only [a,b]
      field_simp
      unfold slack dot k det
      rw [eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left f]
      ring
    · change a i * ((P.v i).2 - x.2) = (b i).2 - (b (i+1)).2
      dsimp only [a,b]
      field_simp
      unfold slack dot k det
      rw [eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left f]
      ring
  have ha (i : Fin n) : 0 < a i := div_pos (h.turn i) (mul_pos (hx _) (hx _))
  have hs : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have sum : ∑ i, a i • P.v i = (∑ i, a i) • x := by
    rw [Finset.sum_smul, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← smul_sub, relation]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) b).symm
  have ht : ∑ i, ((∑ j, a j)⁻¹ * a i) = 1 := by
    rw [← Finset.mul_sum,inv_mul_cancel₀ hs.ne']
  have hh := (convex_convexHull ℝ (range P.v)).sum_mem
    (fun i _ => (mul_pos (inv_pos.mpr hs) (ha i)).le) ht
    (fun i _ => subset_convexHull ℝ _ (mem_range_self i : P.v i ∈ range P.v))
  simp_rw [mul_smul] at hh
  rw [← Finset.smul_sum,sum,inv_smul_smul₀ hs.ne'] at hh
  exact hh

omit [NeZero n] in
private theorem slack_combo (x y : Pt ℝ) (a b : ℝ) (hab : a + b = 1) (i : Fin n) :
    P.slack (a • x + b • y) i = a * P.slack x i + b * P.slack y i := by
  simp [slack,dot]
  linear_combination - P.c i * hab

theorem hull_slacks (h : P.Genuine) :
    convexHull ℝ (range P.v) = {x | ∀ i, 0 ≤ P.slack x i} := by
  apply Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨j,rfl⟩ i
      by_cases a : i = j
      · rw [a,(h.incident j).1]
      by_cases b : i = j+1
      · rw [b,(h.incident j).2]
      exact (h.strict j i a b).le
    · intro x hx y hy a b ha hb hab i
      rw [P.slack_combo x y a b hab]
      exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  · intro x hx
    obtain ⟨z,hz⟩ := P.mean_inside h
    have hs : openSegment ℝ z x ⊆ convexHull ℝ (range P.v) := by
      rintro _ ⟨a,b,ha,hb,hab,rfl⟩
      apply P.weighted_hull h
      intro i
      rw [P.slack_combo z x a b hab]
      exact add_pos_of_pos_of_nonneg (mul_pos ha (hz _)) (mul_nonneg hb.le (hx _))
    exact closure_minimal hs ((finite_range P.v).isClosed_convexHull ℝ)
      (segment_subset_closure_openSegment (right_mem_segment ..))

theorem inside_hull (h : P.Genuine) :
    {x | P.Inside x} = interior (convexHull ℝ (range P.v)) := by
  apply Subset.antisymm
  · apply interior_maximal (fun _ hx => P.weighted_hull h hx)
    simp only [Inside,ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const (show Continuous (fun x => P.slack x i) by
      unfold slack dot
      fun_prop)
  · intro x hx i
    obtain ⟨z,hz⟩ := P.mean_inside h
    have he := AffineMap.lineMap_apply_one (k := ℝ) z x
    obtain ⟨t,ht,hy⟩ := AffineMap.lineMap_continuous.tendsto' _ _ he |>.eventually_mem
      (mem_interior_iff_mem_nhds.mp hx) |>.exists_gt
    rw [P.hull_slacks h] at hy
    have hl := hy i
    rw [AffineMap.lineMap_apply_module,P.slack_combo z x (1-t) t (by ring)] at hl
    exact pos_of_mul_pos_right (by linarith [mul_neg_of_neg_of_pos (sub_neg.mpr ht) (hz i)] :
      0 < t * P.slack x i) (by linarith)

theorem hull_geometry (h : P.Genuine) :
    convexHull ℝ (range P.v) = {x | ∀ i, 0 ≤ P.slack x i} ∧
    {x | P.Inside x} = interior (convexHull ℝ (range P.v)) ∧
    (interior (convexHull ℝ (range P.v))).Nonempty := by
  refine ⟨P.hull_slacks h,P.inside_hull h,?_⟩
  rw [← P.inside_hull h]
  exact P.mean_inside h

end Wach.Frame
