import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The threshold is fixed before specialization. Recursion retains the
entire witness rather than making independent choices of each invariant. -/
noncomputable section
namespace Strengthening
open Filter Topology

theorem height_threshold (k h : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ T : ℕ, 2*k^2+k+1+h ≤ T ∧ 1/ε < (T : ℝ) ∧
      ∀ X Y : ℤ, 1 < X → (T:ℤ)*(X-1) < Y →
      (T:ℤ) < Y ∧ (0:ℝ) < Y ∧ 1/(Y:ℝ) < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  let T := max (2*k^2+k+1+h) N
  have ht : 1/ε < (T:ℝ) := hN.trans_le (by exact_mod_cast (show N ≤ T from le_max_right _ _))
  refine ⟨T,le_max_left _ _,ht,?_⟩
  intro X Y hx hy
  have hu : (T:ℤ) ≤ (T:ℤ)*(X-1) := le_mul_of_one_le_right (by positivity) (by omega)
  have hv := hu.trans_lt hy
  have ht' : 1/ε < (Y:ℝ) := ht.trans (by exact_mod_cast hv)
  have hp : (0:ℝ) < Y := (one_div_pos.mpr he).trans ht'
  exact ⟨hv,hp, (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp ht')⟩

theorem half_limit (v : ℕ → ℝ) (hp : ∀ j, 0 < v j)
    (hh : ∀ j, v (j+1) < v j / 2) : Tendsto v atTop (𝓝 0) := by
  have up (j : ℕ) : v j ≤ v 0 * (1/2)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,← mul_assoc]
      linarith [hh j]
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (v 0)
  rw [mul_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun j => (hp j).le) up

/-- Index j corresponds to the (j+1)-st geometric witness. -/
theorem choose_sequence {W : Type*} (v : W → ℝ) (good : ℕ → W → Prop)
    (available : ∀ h : ℕ, 1 ≤ h → ∀ ε : ℝ, 0 < ε →
      ∃ w, good h w ∧ 0 < v w ∧ v w < ε) :
    ∃ w : ℕ → W, (∀ j, good (j+1) (w j) ∧ 0 < v (w j) ∧ v (w (j+1)) < v (w j)/2) ∧
      Tendsto (fun j => v (w j)) atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ => j+1) atTop atTop := by
  let A := {w : W // 0 < v w}
  have get (j : ℕ) (e : ℝ) (he : 0 < e) : ∃ a : A, good (j+1) a.val ∧ v a.val < e := by
    obtain ⟨w,hg,hp,hb⟩ := available (j+1) (by omega) e he
    exact ⟨⟨w,hp⟩,hg,hb⟩
  choose pick spec using get
  let seq : ℕ → A := Nat.rec (pick 0 1 one_pos)
    (fun j a => pick (j+1) (v a.val / 2) (half_pos a.property))
  have step (j : ℕ) : good (j+1+1) (seq (j+1)).val ∧
      v (seq (j+1)).val < v (seq j).val / 2 :=
    spec (j+1) _ (half_pos (seq j).property)
  have valid (j : ℕ) : good (j+1) (seq j).val := by
    cases j with
    | zero => exact (spec 0 1 one_pos).1
    | succ j => exact (step j).1
  exact ⟨fun j => (seq j).val, fun j => ⟨valid j,(seq j).property,(step j).2⟩,
    half_limit _ (fun j => (seq j).property) (fun j => (step j).2),
    tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id⟩

end Strengthening
