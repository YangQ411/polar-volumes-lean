import Results.DistributionPoisson
import Results.LiftedField
import Mathlib.Topology.MetricSpace.Contracting
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set Filter MeasureTheory Lifted
open scoped Topology
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000

structure Node where
  x : E
instance : TopologicalSpace Node := ⊥
instance : DiscreteTopology Node := ⟨rfl⟩

def weight (α : ℝ) (x y : Node) := (dist x.x y.x ^ α)⁻¹
abbrev Source (α : ℝ) := Field (weight α) ℝ
variable {α M : ℝ}
def data (u : Source α) (x : E) := u.val.1 ⟨x⟩

lemma data_bound (u : Source α) : Bound univ α ‖u‖ (data u) := by
  refine ⟨fun x _ => point_bound u ⟨x⟩,?_⟩
  intro x _ y _
  by_cases he : x = y
  · subst y
    rw [sub_self,abs_zero]
    exact mul_nonneg (norm_nonneg u) (Real.rpow_nonneg dist_nonneg _)
  have hp := Real.rpow_pos_of_pos (dist_pos.mpr he) α
  have h := diff_bound u ⟨x⟩ ⟨y⟩
  change ‖(dist x y ^ α)⁻¹ • (data u x - data u y)‖ ≤ ‖u‖ at h
  rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_eq_div] at h
  exact (div_le_iff₀ hp).mp h

lemma bound_pack {f : E → ℝ} (hm : 0 ≤ M) (hf : Bound univ α M f) :
    ∃ v : Source α, ‖v‖ ≤ M ∧ data v = f := by
  have H (x y : Node) : ‖weight α x y • (f x.x - f y.x)‖ ≤ M := by
    by_cases he : x.x = y.x
    · simp [he,hm]
    have hp := Real.rpow_pos_of_pos (dist_pos.mpr he) α
    rw [weight,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_eq_div]
    exact (div_le_iff₀ hp).mpr (hf.2 _ trivial _ trivial)
  let v := pack (weight α) (fun x => f x.x) M (fun x => hf.1 _ trivial) H
  exact ⟨v,field_le v hm (fun _ => hf.1 _ trivial) H,rfl⟩

lemma data_le {u : Source α} (hm : 0 ≤ M) (h : Bound univ α M (data u)) :
    ‖u‖ ≤ M := by
  obtain ⟨v,hv,e⟩ := bound_pack hm h
  have he : v = u := field_ext _ _ (fun x => congrFun e x.x)
  exact he ▸ hv

lemma data_cont (hα : 0 < α) (u : Source α) : Continuous (data u) :=
  holder_continuous (M:=‖u‖) hα (fun x y => (data_bound u).2 _ trivial _ trivial)

theorem source_fixed {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (q : X → X) (h0 : q 0 = 0) (h : ∀ x y, ‖q x - q y‖ ≤ 1/2 * ‖x-y‖) (b : X) :
    ∃ u, u = b - q u ∧ ‖u‖ ≤ 2 * ‖b‖ := by
  have hc : ContractingWith (1/2) (fun x => b - q x) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_left,norm_sub_rev (q y)]
    simpa using h x y
  let u := ContractingWith.fixedPoint _ hc
  have he : u = b - q u := hc.fixedPoint_isFixedPt.symm
  have hb := h u 0
  rw [h0,sub_zero,sub_zero] at hb
  have hh := norm_sub_le b (q u)
  rw [← he] at hh
  exact ⟨u,he,by linarith⟩

#print axioms data_bound
#print axioms source_fixed
end PolarVolumes.Schauder.Newton
