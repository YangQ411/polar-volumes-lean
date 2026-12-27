import Results.EBanachNormalizeBound
import Results.EBanachNormalizePull
noncomputable section
namespace PolarVolumes.LocalLift
open Area Set Filter Lifted Schauder Schauder.Newton
open scoped Topology ContDiff Matrix MatrixOrder Spatial
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
namespace ChartNorm

private theorem operator_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖ := T.bound

local instance (priority := high) holderJetGroup : NormedAddCommGroup ChartJet := by infer_instance
local instance (priority := high) holderJetSpace : NormedSpace ℝ ChartJet := by infer_instance

variable {J : Type} {A : Cover J Z4 Plane} {α : ℝ}
    (u : A.TwoSpace α) (ha : 0 < α) (hl : α < 1) (i : J) {x : Z4}

include ha hl in
theorem jet_bound (hx : x ∈ A.U i) (L : E →L[ℝ] Z4) :
    let v := (jetValue u ∘ A.proj i) ∘ shift x L
    ∃ a M : ℝ, 0 < a ∧ a < 1 ∧ 0 ≤ M ∧ ∃ B ∈ 𝓝 (0:E),
      ∀ y ∈ B, ∀ z ∈ B, ‖entries v y - entries v z‖ ≤ M * dist y z ^ a := by
  intro v
  let M := max ‖u.val.1.val‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖)
  have hm : 0 ≤ M := le_max_of_le_left (norm_nonneg _)
  let T := shift x L
  have ht : Continuous T := (shift_smooth x L).continuous
  have hb : T ⁻¹' (A.U i) ∈ 𝓝 (0:E) := (ht.continuousAt).preimage_mem_nhds
    ((A.op i).mem_nhds (show T 0 ∈ A.U i by rw [show T 0 = x from shift_zero x L];exact hx))
  have hd (y : E) (hy : T y ∈ A.U i) :
      entries v y = pull L (chartEntries (jetValue u ∘ A.proj i) (T y)) := by
    apply jet_shift (u:=jetValue u ∘ A.proj i)
    filter_upwards [(A.op i).mem_nhds hy] with z hz
    exact (lifted_c2 u i ha).contDiffAt ((A.op i).mem_nhds hz)
  obtain ⟨C,hC,hB⟩ := operator_bound (X:=ChartJet) (Y:=FullJet) (pull L)
  refine ⟨α,C * M * ‖L‖ ^ α,ha,hl,by positivity,_,hb,?_⟩
  intro y hy z hz
  rw [hd _ hy,hd _ hz,← map_sub]
  have he : dist (T y) (T z) ≤ ‖L‖ * dist y z := by
    rw [dist_eq_norm,dist_eq_norm]
    change ‖(x + L y) - (x + L z)‖ ≤ _
    rw [add_sub_add_left_eq_sub,← map_sub]
    exact L.le_opNorm _
  have hr := Real.rpow_le_rpow dist_nonneg he ha.le
  rw [Real.mul_rpow (norm_nonneg _) dist_nonneg] at hr
  apply (hB _).trans
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((chart_bound u i hy hz).trans
    (mul_le_mul_of_nonneg_left hr hm)) hC.le

#print axioms jet_bound
end ChartNorm
end PolarVolumes.LocalLift
