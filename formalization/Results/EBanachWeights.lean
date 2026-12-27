import Results.EBanachMoments
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

noncomputable section
namespace PolarVolumes.LocalLift.Seeley
open Filter Set
set_option maxHeartbeats 950000

abbrev Node := Σ n : ℕ, Fin (n+1)

/-- A single system of negative dilation factors works at all derivative orders. -/
theorem moments :
    ∃ b c : Node → ℝ, (∀ j, b j ≤ -1) ∧
      (∀ k : ℕ, Summable fun j => |c j * (b j)^k|) ∧
      ∀ k : ℕ, ∑' j, c j * (b j)^k = 1 := by
  choose d w hd hw hb using moments_scaled
  let block (n : ℕ) (a : ℝ) (k : ℕ) := ∑ j, w n a j * d n a j ^ k
  let gap : ℕ → ℕ → ℝ := Nat.rec (fun _ => 1) (fun n g k => g k - block n (g n) k)
  let b : Node → ℝ := fun i => d i.1 (gap i.1 i.1) i.2
  let c : Node → ℝ := fun i => w i.1 (gap i.1 i.1) i.2
  have hsum (k : ℕ) : Summable fun j => |c j * (b j)^k| := by
    refine (summable_sigma_of_nonneg (f:=fun j => |c j * (b j)^k|) (fun _ => abs_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    apply Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [tsum_fintype,Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))]
    exact hb n (gap n n) k hn
  refine ⟨b,c,fun j => hd _ _ _,hsum,?_⟩
  intro k
  have hs : Summable (fun j => c j * (b j)^k) := summable_abs_iff.mp (hsum k)
  have htel (n : ℕ) :
      ∑ i ∈ Finset.range n, block i (gap i i) k = 1 - gap n k := by
    induction n with
    | zero => simp [gap]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      change _ = 1 - (gap n k - block n (gap n n) k)
      ring
  have he (n : ℕ) : (∑' j : Fin (n+1), c ⟨n,j⟩ * b ⟨n,j⟩ ^ k) = block n (gap n n) k :=
    tsum_fintype _
  rw [hs.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  simp_rw [he]
  rw [tsum_eq_sum (s:=Finset.range (k+1)),htel]
  · change 1 - (gap k k - block k (gap k k) k) = 1
    simp [block,hw _ _ _ le_rfl]
  · intro n hn
    have hkn : k < n := by simpa using hn
    exact (hw n (gap n n) k hkn.le).trans (by simp [hkn.ne])

#print axioms moments
end PolarVolumes.LocalLift.Seeley
