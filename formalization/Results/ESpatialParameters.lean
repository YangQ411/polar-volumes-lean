import Results.ESpatialLimitBranch
import Results.ESpatialBump
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton


def base (r : ℝ) (h : E) (J : E → FullJet) (x : E) : Params :=
  (((r,h), entries η x),(r • clip x,J (r • clip x)))

theorem parameter_fields {β : ℝ} (hb : 0 < β) (hl : β < 1) {J : E → FullJet}
    {d : ℝ → SectionSpace β FullJet} (ht : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 0))
    (hv : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x, readAt (d r) x = J (r • clip x) - J 0) :
    ∃ (b : SectionSpace β Params) (p : ℝ → E → SectionSpace β Params),
      (∀ x, readAt b x = frozen (entries η x) (J 0)) ∧
      Tendsto (fun r => p r 0) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      (∀ r, ContDiff ℝ ∞ (p r)) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h x, readAt b x + readAt (p r h) x = base r h J x := by
  obtain ⟨e,he⟩ := cutoff_section hb hl
  obtain ⟨c,hc⟩ := smooth_section (f:=clip) hb hl
    (cut.contDiff.smul contDiff_id) cut.hasCompactSupport.smul_right
  obtain ⟨L,hL⟩ := constant_exists (V:=ℝ × E) β
  obtain ⟨K,hK⟩ := constant_exists (V:=FullJet) β
  obtain ⟨A,hA⟩ := join_exists (V:=ℝ × E) (W:=FullJet) β
  obtain ⟨B,hB⟩ := join_exists (V:=E) (W:=FullJet) β
  obtain ⟨M,hM⟩ := join_exists (V:=(ℝ × E) × FullJet) (W:=E × FullJet) β
  let b := M (A (L (0,0),e),B (0,K (J 0)))
  let p := fun r h => M (A (L (r,h),0),B (r • c,d r))
  have hz (x) : readAt b x = frozen (entries η x) (J 0) := by
    simp only [b,hM,hA,hB,hL,hK,he]
    rfl
  refine ⟨b,p,hz,?_,?_,?_⟩
  · have hu : ContinuousAt (fun s : ℝ × SectionSpace β FullJet =>
        M (A (L (s.1,0),0),B (s.1 • c,s.2))) (0,0) := by fun_prop
    have hh := hu.tendsto.comp ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ht)
    have hi : M (A (L (0,0),0),B (0,0)) = 0 := by
      rw [show ((0:ℝ),(0:E)) = (0:ℝ × E) from rfl,map_zero]
      change M (A 0,B 0) = 0
      rw [map_zero,map_zero]
      exact map_zero M
    simpa [p,Function.comp_def,hi] using! hh
  · intro r
    unfold p
    fun_prop
  filter_upwards [hv] with r hr h x
  simp only [p,hz,hM,hA,hB,hL,hr]
  have hcx : readAt (r • c) x = r • clip x := congrArg (r • ·) (hc x)
  rw [hcx]
  change (((0,0),entries η x),(0,J 0)) + (((r,h),0),(r • clip x,J (r • clip x) - J 0)) = _
  simp [base]
#print axioms parameter_fields
end PolarVolumes.Spatial
