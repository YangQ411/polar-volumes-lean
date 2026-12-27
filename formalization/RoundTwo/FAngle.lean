import RoundTwo.FCBase
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Effective periods in the original three coordinates -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace RoundTwo.FA

abbrev Angle := Fin 3 → ℝ
abbrev Coord := FC.Moment × Angle

def period : ℝ := 2 * Real.pi
theorem period_pos : 0 < period := by unfold period; positivity

def box : Set Angle := Set.pi univ fun _ => Ico 0 period

def equivalent (u v : Angle) : Prop :=
  ∃ m : Fin 3 → ℤ, ∀ i, u i - v i = period * (m i : ℝ)

theorem box_measurable : MeasurableSet box :=
  MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ico)

theorem box_volume : volume box = ENNReal.ofReal period ^ 3 := by
  unfold box
  rw [Real.volume_pi_Ico (a := fun _ : Fin 3 => 0) (b := fun _ => period)]
  simp

theorem representative (u : Angle) : ∃ v ∈ box, equivalent u v := by
  let m := fun i => ⌊u i / period⌋
  refine ⟨fun i => u i - period * m i, ?_, m, fun i => by dsimp; ring⟩
  intro i _
  have a : (m i : ℝ) * period ≤ u i := (le_div_iff₀ period_pos).mp (Int.floor_le _)
  have b : u i < ((m i : ℝ) + 1) * period :=
    (div_lt_iff₀ period_pos).mp (Int.lt_floor_add_one _)
  change 0 ≤ u i - period * m i ∧ u i - period * m i < period
  constructor <;> linarith

theorem uniqueness {u v : Angle} (hu : u ∈ box) (hv : v ∈ box)
    (e : equivalent u v) : u = v := by
  obtain ⟨m,hm⟩ := e
  funext i
  obtain ⟨a,b⟩ : 0 ≤ u i ∧ u i < period := hu i (mem_univ _)
  obtain ⟨c,d⟩ : 0 ≤ v i ∧ v i < period := hv i (mem_univ _)
  have l : (-1:ℝ) < m i := by
    apply (mul_lt_mul_iff_right₀ period_pos).mp
    linarith [hm i]
  have r : (m i : ℝ) < 1 := by
    apply (mul_lt_mul_iff_right₀ period_pos).mp
    linarith [hm i]
  have l' : (-1:ℤ) < m i := by exact_mod_cast l
  have r' : m i < 1 := by exact_mod_cast r
  have h : m i = 0 := by omega
  exact sub_eq_zero.mp (by rw [hm i, h, Int.cast_zero, mul_zero])

end RoundTwo.FA
