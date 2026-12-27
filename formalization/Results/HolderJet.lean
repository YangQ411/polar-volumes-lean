import Results.HolderAnnuli
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section
namespace PolarVolumes.Schauder
open Set MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Grad (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Hess (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Grad E

/-- Bounds on the full second jet on an open set, using the operator norm. -/
def Jet (U : Set E) (α M : ℝ) (u : E → ℝ) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (fderiv ℝ u) x ∧
    |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M) ∧
  ∀ x ∈ U, ∀ y ∈ U,
    ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ M * (dist x y)^α

lemma op_bound {M : ℝ} (hp : 0 ≤ M) (A : Hess E)
    (h : ∀ v w, |A v w| ≤ M*‖v‖*‖w‖) : ‖A‖ ≤ M := by
  refine A.opNorm_le_bound hp fun v => (A v).opNorm_le_bound (by positivity) fun w => ?_
  rw [Real.norm_eq_abs]
  exact h v w

lemma vector_sum {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {u : ℕ → Y} (h : Summable u) (L : Y →L[ℝ] ℝ) :
    L (∑' n, u n) = ∑' n, L (u n) :=
  L.map_tsum h

set_option maxHeartbeats 1400000 in
lemma hess_sum {A : ℕ → Hess E} (h : Summable A) (v w : E) :
    (∑' n, A n) v w = ∑' n, A n v w := by
  let lv := ContinuousLinearMap.apply ℝ (Grad E) v
  let lw := ContinuousLinearMap.apply ℝ ℝ w
  exact (lw.comp lv).map_tsum h

theorem jet_series {u : ℕ → E → ℝ} {g : ℕ → E → Grad E} {H : ℕ → E → Hess E}
    {a : ℕ → ℝ} (ha : Summable a)
    (du : ∀ n x, HasFDerivAt (u n) (g n x) x)
    (dg : ∀ n x, HasFDerivAt (g n) (H n x) x)
    (hb : ∀ n x, |u n x| ≤ a n ∧ ‖g n x‖ ≤ a n ∧ ‖H n x‖ ≤ a n)
    (α M : ℝ) (hp : 0 ≤ M)
    (he : ∀ v w, Bound univ α (M*‖v‖*‖w‖) (fun x => ∑' n, H n x v w)) :
    Jet univ α ((∑' n, a n) + M) (fun x => ∑' n, u n x) := by
  have b {Y : Type} [NormedAddCommGroup Y] [CompleteSpace Y] (l : ℕ → Y)
      (h : ∀ n, ‖l n‖ ≤ a n) : Summable l ∧ ‖∑' n, l n‖ ≤ ∑' n, a n := by
    have t := Summable.of_nonneg_of_le (fun n => norm_nonneg (l n)) h ha
    exact ⟨Summable.of_norm_bounded ha h,(norm_tsum_le_tsum_norm t).trans (t.tsum_le_tsum h ha)⟩
  have su (x) := b (fun n => u n x) (fun n => by rw [Real.norm_eq_abs]; exact (hb n x).1)
  have sg (x) := b (fun n => g n x) (fun n => (hb n x).2.1)
  have sh (x) := b (fun n => H n x) (fun n => (hb n x).2.2)
  have hu (x) := hasFDerivAt_tsum ha du (fun n y => (hb n y).2.1) (su 0).1 x
  have hg (x) := hasFDerivAt_tsum ha dg (fun n y => (hb n y).2.2) (sg 0).1 x
  have eu : fderiv ℝ (fun x => ∑' n, u n x) = fun x => ∑' n, g n x := funext fun x => (hu x).fderiv
  have eg : fderiv ℝ (fun x => ∑' n, g n x) = fun x => ∑' n, H n x := funext fun x => (hg x).fderiv
  unfold Jet
  rw [eu,eg]
  constructor
  · intro x _
    have h := le_add_of_nonneg_right (a:=(∑' n, a n)) hp
    exact ⟨(hu x).differentiableAt,(hg x).differentiableAt,by rw [← Real.norm_eq_abs]; exact (su x).2.trans h,
      (sg x).2.trans h,(sh x).2.trans h⟩
  intro x _ y _
  have h0 : 0 ≤ ∑' n, a n := (norm_nonneg _).trans (su 0).2
  apply op_bound (by positivity)
  intro v w
  simp only [sub_apply,hess_sum (sh x).1,hess_sum (sh y).1]
  refine ((he v w).2 x trivial y trivial).trans ?_
  have hd : 0 ≤ (dist x y)^α := by positivity
  nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg h0 hd) (norm_nonneg v)) (norm_nonneg w)]

#print axioms jet_series
end PolarVolumes.Schauder
