import Results.LiftedLog
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
variable {K V W X : Type} [TopologicalSpace K] [DiscreteTopology K]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w : K → K → ℝ}

theorem contracted (a : Field w (V →L[ℝ] W)) (b : Field w V) :
    ∃ c : Field w W, ‖c‖ ≤ 2 * ‖a‖ * ‖b‖ ∧
      ∀ x, c.val.1 x = a.val.1 x (b.val.1 x) := by
  have h (x : K) : ‖a.val.1 x (b.val.1 x)‖ ≤ 2*‖a‖*‖b‖ := by
    refine ((a.val.1 x).le_opNorm _).trans ?_
    exact mul_le_mul ((point_bound a x).trans (by linarith [norm_nonneg a])) (point_bound b x)
      (norm_nonneg _) (by positivity)
  have d (x y : K) :
      ‖w x y • (a.val.1 x (b.val.1 x) - a.val.1 y (b.val.1 y))‖ ≤ 2*‖a‖*‖b‖ := by
    have h₁ := ((w x y • (a.val.1 x - a.val.1 y)).le_opNorm (b.val.1 x)).trans
      (mul_le_mul (diff_bound a x y) (point_bound b x) (norm_nonneg _) (norm_nonneg _))
    have h₂ := ((a.val.1 y).le_opNorm (w x y • (b.val.1 x - b.val.1 y))).trans
      (mul_le_mul (point_bound a y) (diff_bound b x y) (norm_nonneg _) (norm_nonneg _))
    have t := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    simp only [smul_apply,sub_apply,map_smul,map_sub,
      ← smul_add,sub_add_sub_cancel] at t
    rw [two_mul,add_mul]
    exact t
  let c := pack w (fun x => a.val.1 x (b.val.1 x)) _ h d
  exact ⟨c,field_le c (by positivity) h d,fun _ => rfl⟩

def continuously {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (b : A → B → C)
    (h1 : ∀ u v z, b (u+v) z = b u z + b v z)
    (h2 : ∀ (c : ℝ) u v, b (c • u) v = c • b u v)
    (h3 : ∀ u v z, b u (v+z) = b u v + b u z)
    (h4 : ∀ (c : ℝ) u v, b u (c • v) = c • b u v)
    (h : ∀ u v, ‖b u v‖ ≤ 2 * ‖u‖ * ‖v‖) : A →L[ℝ] B →L[ℝ] C :=
  (LinearMap.mk₂ ℝ b h1 h2 h3 h4).mkContinuous₂ 2 h

def contract (w : K → K → ℝ) :
    Field w (V →L[ℝ] W) →L[ℝ] Field w V →L[ℝ] Field w W :=
  continuously (A:=Field w (V →L[ℝ] W)) (B:=Field w V) (C:=Field w W) (fun a b => (contracted a b).choose)
    (fun a b z => field_ext _ _ fun x => by
      change _ = (contracted a z).choose.val.1 x + (contracted b z).choose.val.1 x
      rw [(contracted _ _).choose_spec.2,(contracted a z).choose_spec.2,(contracted b z).choose_spec.2]
      rfl)
    (fun t a z => field_ext _ _ fun x => by
      change _ = t • (contracted a z).choose.val.1 x
      rw [(contracted _ _).choose_spec.2,(contracted a z).choose_spec.2]
      rfl)
    (fun a b z => field_ext _ _ fun x => by
      change _ = (contracted a b).choose.val.1 x + (contracted a z).choose.val.1 x
      rw [(contracted _ _).choose_spec.2,(contracted a b).choose_spec.2,(contracted a z).choose_spec.2]
      exact map_add (a.val.1 x) (b.val.1 x) (z.val.1 x))
    (fun t a b => field_ext _ _ fun x => by
      change _ = t • (contracted a b).choose.val.1 x
      rw [(contracted _ _).choose_spec.2,(contracted a b).choose_spec.2]
      exact map_smul (a.val.1 x) t (b.val.1 x))
    (fun a b => (contracted a b).choose_spec.1)

theorem contract_at (a : Field w (V →L[ℝ] W)) (b : Field w V) (x : K) :
    (contract w a b).val.1 x = a.val.1 x (b.val.1 x) :=
  (contracted a b).choose_spec.2 x

#print axioms contract_at
end PolarVolumes.Spatial

