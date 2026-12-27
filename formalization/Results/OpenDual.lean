import Results.OpenPullback
noncomputable section
namespace PolarVolumes.OpenPath
open Lifted
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 150000
variable {K V : Type} [TopologicalSpace K] [DiscreteTopology K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : K → K → ℝ}

theorem dual_field (a : Field w (V →L[ℝ] ℝ)) :
    ∃ L : Field w V →L[ℝ] X0 w id,
      ∀ b x, val (L b) x = a.val.1 x (b.val.1 x) := by
  let M := 2*‖a‖
  have h (b : Field w V) (x : K) : |a.val.1 x (b.val.1 x)| ≤ ‖a‖ * ‖b‖ :=
    ((a.val.1 x).le_opNorm _).trans (mul_le_mul (point_bound a x) (point_bound b x)
      (norm_nonneg _) (norm_nonneg _))
  have f (b : Field w V) (x : K) : |a.val.1 x (b.val.1 x)| ≤ M * ‖b‖ :=
    (h b x).trans (by unfold M; nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)])
  have d (b : Field w V) (x y : K) :
      |w x y * (a.val.1 x (b.val.1 x) - a.val.1 y (b.val.1 y))| ≤ M * ‖b‖ := by
    have h₁ := ((w x y • (a.val.1 x - a.val.1 y)).le_opNorm (b.val.1 x)).trans
      (mul_le_mul (diff_bound a x y) (point_bound b x) (norm_nonneg _) (norm_nonneg _))
    have h₂ := ((a.val.1 y).le_opNorm (w x y • (b.val.1 x - b.val.1 y))).trans
      (mul_le_mul (point_bound a y) (diff_bound b x y) (norm_nonneg _) (norm_nonneg _))
    have t := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    simp only [smul_apply,sub_apply,map_smul,map_sub,
      smul_eq_mul,← mul_add,sub_add_sub_cancel,Real.norm_eq_abs] at t
    unfold M
    rw [two_mul,add_mul]
    rwa [mul_add] at t
  let m (b : Field w V) := bundle w id _ _ (f b) (d b) (fun x y e => by rw [show x=y from e])
  let L : Field w V →ₗ[ℝ] X0 w id :=
    { toFun := m
      map_add' := fun b c => xext fun x => map_add (a.val.1 x) (b.val.1 x) (c.val.1 x)
      map_smul' := fun t b => xext fun x => map_smul (a.val.1 x) t (b.val.1 x) }
  have hl (b : Field w V) : ‖L b‖ ≤ M * ‖b‖ := xle (m b) (by unfold M; positivity) (f b) (d b)
  refine ⟨boundedMap (E:=Field w V) (V:=X0 w id) L M hl,?_⟩
  intro b x
  rfl
#print axioms dual_field
end PolarVolumes.OpenPath