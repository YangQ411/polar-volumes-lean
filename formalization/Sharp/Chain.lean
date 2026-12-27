import Sharp.ChainRay
/-! Signed-product primitive edges and integral lifts with all strict supports. -/
namespace Sharp
open RoundTwo.Gen Filter

variable {m : ℕ}

namespace Chain
theorem current_y (s : Param m ℤ) (i : Fin (m+1)) :
    (point s (idx i)).2 = (i.val : ℤ) + m * (xx s (idx i) - 1) + prodX s * uu s (idx i) := by
  simp [point, idx]

theorem next_y (s : Param m ℤ) (i : Fin (m+1)) :
    (point s (σ m (idx i))).2 = (i.val : ℤ) + 1 + m * (xx s (σ m (idx i)) - 1) +
      prodX s * uu s (σ m (idx i)) := by
  have h := edge_index (idx i)
  split at h
  · rename_i he
    have h' := congrArg Fin.val he
    simp [idx] at h'
    simp only [point, xx, uu, h, h']
    simp
  · have h' : (σ m (idx i)).val = i.val + 3 := h
    simp only [point,h']
    simp

theorem signed (s : Param m ℤ) (i : Fin (m+1)) :
    (point s (σ m (idx i))).2 - (point s (idx i)).2 =
      1 + dx s i * ((m:ℤ) + (∏ j ∈ Finset.univ.erase i, dx s j) *
        (uu s (σ m (idx i)) - uu s (idx i))) := by
  have he : prodX s = dx s i * ∏ j ∈ Finset.univ.erase i, dx s j :=
    (Finset.mul_prod_erase Finset.univ (dx s) (Finset.mem_univ i)).symm
  rw [current_y,next_y,he]
  unfold dx
  ring

theorem units (s : Param m ℤ) (j : Index m) :
    IsCoprime ((point s (σ m j)).1-(point s j).1) ((point s (σ m j)).2-(point s j).2) := by
  by_cases hj : j.val < 2
  · have hne : j ≠ Fin.last (m+2) := by
      intro h
      rw [h, Fin.val_last] at hj
      omega
    have hn := (edge_index j).trans (ite_eq_right hne)
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h|h
    · exact ⟨0,-1,by simp only [point,xx,hn,h]; simp⟩
    · exact ⟨1,0,by simp only [point,xx,hn,h]; simp⟩
  let i : Fin (m+1) := ⟨j.val - 2,by omega⟩
  have he : idx i = j := Fin.ext (show j.val - 2 + 2 = j.val by omega)
  rw [← he,signed]
  change IsCoprime (dx s i) (1 + dx s i * _)
  exact ⟨-((m:ℤ) + (∏ j ∈ Finset.univ.erase i, dx s j) *
    (uu s (σ m (idx i)) - uu s (idx i))), 1, by ring⟩
end Chain

theorem B1 (s : Param m ℤ) :
    (∀ i : Fin (m+1), (point s (σ m (idx i))).2 - (point s (idx i)).2 =
      1 + dx s i * ((m:ℤ) + (∏ j ∈ Finset.univ.erase i, dx s j) *
        (uu s (σ m (idx i)) - uu s (idx i)))) ∧
    ∀ j, IsCoprime ((point s (σ m j)).1-(point s j).1) ((point s (σ m j)).2-(point s j).2) :=
  ⟨Chain.signed s,Chain.units s⟩

namespace Chain

def horizontal (a : ℕ) (b : Param m ℤ) : Param m ℤ :=
  fun j => if j.2 then b j else b j % a + (a : ℤ) * j.1.val

theorem horizontal_class (a : ℕ) (b : Param m ℤ) : Class a b (horizontal a b) := by
  rintro ⟨j,v⟩
  cases v <;> simp [horizontal, Int.ModEq]

theorem horizontal_gt (a : ℕ) (ha : 1 ≤ a) (b : Param m ℤ) (j : Index m) (hj : 2 < j.val) :
    1 < xx (horizontal a b) j := by
  have ha' : 0 < (a:ℤ) := by omega
  have h0 := Int.emod_nonneg (b (j,false)) ha'.ne'
  have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ (a:ℤ) by omega) (Int.natCast_nonneg j.val)
  simp only [xx,ite_eq_right (show ¬ j.val < 2 by omega),ite_eq_right (show j.val ≠ 2 by omega),
    horizontal, Bool.false_eq_true, ↓reduceIte]
  omega

theorem horiz_inc (a : ℕ) (ha : 1 ≤ a) (b : Param m ℤ)
    (i j : Index m) (hi : 1 ≤ i.val) (hij : i.val < j.val) :
    xx (horizontal a b) i < xx (horizontal a b) j := by
  by_cases hj : j.val = 2
  · simp [xx,hj,show i.val = 1 by omega]
  have hj' := horizontal_gt a ha b j (by omega)
  by_cases hi' : i.val ≤ 2
  · rcases (show i.val = 1 ∨ i.val = 2 by omega) with h|h
    · rw [show xx (horizontal a b) i = 0 by simp [xx,h]]
      omega
    · rw [show xx (horizontal a b) i = 1 by simp [xx,h]]
      exact hj'
  have ha' : 0 < (a:ℤ) := by omega
  have h0 := Int.emod_nonneg (b (j,false)) ha'.ne'
  have h1 := Int.emod_lt_of_pos (b (i,false)) ha'
  have h2 := mul_le_mul_of_nonneg_left (show (i.val:ℤ)+1 ≤ j.val by omega) ha'.le
  rw [mul_add,mul_one] at h2
  simp only [xx,ite_eq_right (show ¬ i.val < 2 by omega),ite_eq_right (show i.val ≠ 2 by omega),
    ite_eq_right (show ¬ j.val < 2 by omega),ite_eq_right hj,horizontal,Bool.false_eq_true,↓reduceIte]
  omega

theorem horiz_pos (a : ℕ) (ha : 1 ≤ a) (b : Param m ℤ)
    (i : Index m) (hi : 2 ≤ i.val) : 0 < xx (horizontal a b) i := by
  by_cases h : i.val = 2
  · simp [xx,h]
  have := horizontal_gt a ha b i (by omega)
  omega

theorem product_ne (a : ℕ) (ha : 1 ≤ a) (b : Param m ℤ) :
    prodX (horizontal a b) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have h := edge_index (idx i)
  have hi : 2 ≤ (idx i).val := by simp [idx]
  split at h
  · have hp := horiz_pos a ha b (idx i) hi
    have hn : xx (horizontal a b) (σ m (idx i)) = 0 := by simp only [xx,h]; simp
    rw [dx,hn]
    omega
  exact sub_ne_zero.mpr (horiz_inc a ha b (idx i) (σ m (idx i)) (by omega) (by omega)).ne'

def liftRay (a : ℕ) (s : Param m ℤ) (L : ℤ) : Param m ℤ :=
  fun j => if j.2 then s j + (a:ℤ) * (prodX s * L * (xx s j.1 * (xx s j.1 - 1))) else s j

theorem liftRay_class (a : ℕ) (s : Param m ℤ) (L : ℤ) : Class a s (liftRay a s L) := by
  rintro ⟨i,b⟩
  cases b
  · exact Int.ModEq.refl _
  exact Int.ModEq.symm (Int.modEq_iff_add_fac.mpr ⟨_, rfl⟩)

theorem liftRay_x (a : ℕ) (s : Param m ℤ) (L : ℤ) (i : Index m) :
    xx (liftRay a s L) i = xx s i := by
  simp [xx,liftRay]

theorem liftRay_prod (a : ℕ) (s : Param m ℤ) (L : ℤ) : prodX (liftRay a s L) = prodX s := by
  simp only [prodX,dx,liftRay_x]

theorem liftRay_point (a : ℕ) (s : Param m ℤ) (L : ℤ) :
    point (liftRay a s L) = bend (((a:ℤ) * (prodX s)^2) * L) ∘ point s := by
  funext i
  by_cases hi : i.val ≤ 2
  · have hu : uu (liftRay a s L) i = uu s i := by simp [uu,hi]
    have hf : xx s i * (xx s i - 1) = 0 := by
      rcases hi.eq_or_lt with h|h
      · simp [xx,h]
      simp [xx,h]
    simp only [Function.comp_apply,point,liftRay_prod,liftRay_x,bend,hu,hf,mul_zero,add_zero]
  have hu : uu (liftRay a s L) i =
      uu s i + (a:ℤ) * (prodX s * L * (xx s i * (xx s i - 1))) := by
    simp [uu,hi,liftRay]
  simp only [Function.comp_apply,point,liftRay_prod,liftRay_x,bend,hu,
    ite_eq_right (show i.val ≠ 0 by omega),ite_eq_right (show i.val ≠ 1 by omega),Prod.mk.injEq,true_and]
  ring

theorem construct (m a : ℕ) (ha : 1 ≤ a) (b : Param m ℤ) :
    ∃ s : Param m ℤ, Class a b s ∧ prodX s ≠ 0 ∧ Strict (point s) ∧
      ∀ i j : Index m, 1 ≤ i.val → i.val < j.val → xx s i < xx s j := by
  let p := horizontal a b
  have hD : prodX p ≠ 0 := product_ne a ha b
  have hs := strict_ray (point p)
    (fun i h => by simp [point,xx,h])
    (fun i h => by simp [point,xx,h])
    (horiz_inc a ha b)
    (horiz_pos a ha b)
    ((a:ℤ) * (prodX p)^2)
    (mul_pos (by omega) (sq_pos_of_ne_zero hD))
  obtain ⟨L,_,hL⟩ := ((eventually_gt_atTop (0:ℤ)).and hs).exists
  refine ⟨liftRay a p L,fun i => (liftRay_class a p L i).trans (horizontal_class a b i), ?_, ?_, ?_⟩
  · rw [liftRay_prod]
    exact hD
  · rw [liftRay_point]
    exact hL
  intro i j hi hij
  rw [liftRay_x,liftRay_x]
  exact horiz_inc a ha b i j hi hij

end Chain

theorem B3 (m : ℕ) (_hm : 1 ≤ m) (a : ℕ) (ha : 1 ≤ a) (b : Param m ℤ) :
    ∃ s : Param m ℤ, Class a b s ∧ prodX s ≠ 0 ∧ Strict (point s) := by
  obtain ⟨s,hc,hd,hs,_⟩ := Chain.construct m a ha b
  exact ⟨s,hc,hd,hs⟩

#print axioms B1
#print axioms B3
end Sharp
