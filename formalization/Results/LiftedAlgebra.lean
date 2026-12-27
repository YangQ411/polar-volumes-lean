import Results.LiftedField
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 4000000

namespace PolarVolumes.Lifted
open Set Filter
open scoped Topology
variable {K Q : Type} [TopologicalSpace K] {w : K → K → ℝ} {p : K → Q}

abbrev X0 (w : K → K → ℝ) (p : K → Q) := ↥(compatible w p)
abbrev val (u : X0 w p) (x : K) := u.val.val.1 x

theorem xext {u v : X0 w p} (h : ∀ x, val u x = val v x) : u = v :=
  Subtype.ext (field_ext _ _ h)

theorem val_le (u : X0 w p) (x : K) : |val u x| ≤ ‖u‖ := point_bound u.val x

theorem del_le (u : X0 w p) (x y : K) : |w x y * (val u x - val u y)| ≤ ‖u‖ :=
  diff_bound u.val x y

theorem xle (u : X0 w p) {M : ℝ} (hm : 0 ≤ M) (h : ∀ x, |val u x| ≤ M)
    (d : ∀ x y, |w x y * (val u x - val u y)| ≤ M) : ‖u‖ ≤ M :=
  field_le u.val hm h d

variable [DiscreteTopology K]

def bundle (w : K → K → ℝ) (p : K → Q) (f : K → ℝ) (M : ℝ)
    (h : ∀ x, |f x| ≤ M) (d : ∀ x y, |w x y * (f x - f y)| ≤ M)
    (hc : ∀ x y, p x = p y → f x = f y) : X0 w p := ⟨pack w f M h d,hc⟩

theorem mul_del (u v : X0 w p) (x y : K) :
    |w x y * (val u x * val v x - val u y * val v y)| ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [show w x y * (val u x * val v x - val u y * val v y) =
      w x y * (val u x - val u y) * val v x + val u y * (w x y * (val v x - val v y)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (val u y)]
  exact (add_le_add (mul_le_mul (del_le u x y) (val_le v x) (abs_nonneg _) (norm_nonneg u))
    (mul_le_mul (val_le u y) (del_le v x y) (abs_nonneg _) (norm_nonneg u))).trans (by linarith)

theorem mul_val (u v : X0 w p) (x : K) : |val u x * val v x| ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [abs_mul]
  exact (mul_le_mul (val_le u x) (val_le v x) (abs_nonneg _) (norm_nonneg u)).trans
    (by nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)])

def times (u v : X0 w p) : X0 w p :=
  bundle w p (fun x => val u x * val v x) _ (mul_val u v) (mul_del u v)
    (fun x y h => congrArg₂ (· * ·) (u.property x y h) (v.property x y h))

#print axioms times
end PolarVolumes.Lifted
