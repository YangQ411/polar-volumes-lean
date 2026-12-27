import Sharp.Base
/-! Positivity of every cyclic support test along a parabola ray with fixed errors. -/
namespace Sharp.Chain
open RoundTwo.Gen Filter
variable {m : ℕ}

def bend (t : ℤ) (p : V ℤ) : V ℤ :=
  (p.1, p.2 + t * (p.1*(p.1-1)))

theorem cyc (p : Index m → V ℤ) (i j k : Index m) : turn p i j k = turn p j k i := by
  simp only [turn,det,Prod.fst_sub,Prod.snd_sub]
  ring

theorem bend_det (t : ℤ) (p : Index m → V ℤ) (i j k : Index m) :
    turn (bend t ∘ p) i j k = turn p i j k +
      t * (((p j).1 - (p i).1)*((p k).1 - (p i).1)*((p k).1 - (p j).1)) := by
  simp only [turn,det,Prod.fst_sub,Prod.snd_sub,Function.comp_apply,bend]
  ring

theorem sorted_positive (p : Index m → V ℤ)
    (hzero : ∀ i : Index m, i.val = 0 → p i = (0,1))
    (hone : ∀ i : Index m, i.val = 1 → p i = (0,0))
    (hinc : ∀ i j : Index m, 1 ≤ i.val → i.val < j.val → (p i).1 < (p j).1)
    (hpos : ∀ i : Index m, 2 ≤ i.val → 0 < (p i).1)
    (a : ℤ) (ha : 0 < a) (i j k : Index m)
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    ∀ᶠ L : ℤ in atTop, 0 < turn (bend (a*L) ∘ p) i j k := by
  by_cases h : j.val = 1
  · have hi := hzero i (by omega)
    have hj := hone j h
    have hk := hpos k (by omega)
    exact Eventually.of_forall fun L => by simp [hi,hj,bend,turn,det,hk]
  have h₁ : (p i).1 < (p j).1 := by
    by_cases h' : i.val = 0
    · rw [hzero i h']
      exact hpos j (by omega)
    exact hinc i j (by omega) hij
  have h₂ := hinc j k (by omega) hjk
  have h₃ := lt_trans h₁ h₂
  have he : 0 < a * (((p j).1 - (p i).1)*((p k).1 - (p i).1)*((p k).1 - (p j).1)) :=
    mul_pos ha (mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₃)) (sub_pos.mpr h₂))
  filter_upwards [eventually_gt_atTop (0 : ℤ), eventually_gt_atTop (-turn p i j k)] with L hl hL
  rw [bend_det, mul_right_comm a L]
  have hm := mul_le_mul_of_nonneg_right (show 1 ≤ a * (((p j).1 - (p i).1)*((p k).1 - (p i).1)*((p k).1 - (p j).1)) by omega) hl.le
  linarith only [hm,hL]

theorem edge_index (i : Index m) :
    (σ m i).val = if i = Fin.last (m+2) then 0 else i.val+1 := coe_finRotate i

theorem cyclic_test (p : Index m → V ℤ)
    (hs : ∀ i j k : Index m, i.val < j.val → j.val < k.val → 0 < turn p i j k) :
    Strict p := by
  intro i k hki hkj
  have hr := edge_index i
  split at hr
  · rename_i hi
    have hv : i.val = m+2 := by rw [hi, Fin.val_last]
    rw [cyc]
    apply hs <;> omega
  by_cases h : i.val < k.val
  · apply hs <;> omega
  rw [cyc p i,cyc p (σ m i)]
  apply hs <;> omega

theorem strict_ray (p : Index m → V ℤ)
    (hzero : ∀ i : Index m, i.val = 0 → p i = (0,1))
    (hone : ∀ i : Index m, i.val = 1 → p i = (0,0))
    (hinc : ∀ i j : Index m, 1 ≤ i.val → i.val < j.val → (p i).1 < (p j).1)
    (hpos : ∀ i : Index m, 2 ≤ i.val → 0 < (p i).1)
    (a : ℤ) (ha : 0 < a) :
    ∀ᶠ L : ℤ in atTop, Strict (bend (a*L) ∘ p) := by
  have hs : ∀ᶠ L : ℤ in atTop, ∀ i j k : Index m, i.val < j.val → j.val < k.val →
      0 < turn (bend (a*L) ∘ p) i j k := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => ?_
    by_cases h : i.val < j.val ∧ j.val < k.val
    · exact (sorted_positive p hzero hone hinc hpos a ha i j k h.1 h.2).mono fun _ h' _ _ => h'
    exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim
  exact hs.mono fun L hL => cyclic_test (bend (a*L) ∘ p) hL
end Sharp.Chain
