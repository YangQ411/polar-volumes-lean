import Results.ESpatialTransport
import Results.ESpatialFrozen
import Results.ESpatialIdentify
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

scoped instance (priority := high) paramsGroup : NormedAddCommGroup Params := by infer_instance
scoped instance (priority := high) paramsSpace : NormedSpace ℝ Params := by infer_instance
scoped instance (priority := high) paramsFD : FiniteDimensional ℝ Params := by infer_instance
scoped instance (priority := high) paramsProper : ProperSpace Params := FiniteDimensional.proper ℝ _

theorem regularity_of_witnesses {β : ℝ} (hb : 0 < β) (hl : β < 1)
    (b : SectionSpace β Params) {P : E × FullJet → ℝ} {u : E → ℝ}
    (hP : ContDiff ℝ ∞ P) (hn : Normalized P (entries u 0))
    (he : ∀ x, ∃ a, readAt b x = frozen a (entries u 0))
    {p : ℝ → E → SectionSpace β Params}
    (hp : Tendsto (fun r => p r 0) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hv : ∀ᶠ r in 𝓝[>] (0:ℝ), ContDiffAt ℝ ∞ (p r) 0 ∧
      ∃ z : E → SectionSpace β FullJet, Tendsto z (𝓝 0) (𝓝 0) ∧
      ∀ᶠ h in 𝓝 (0:E), Witness (forcing P) correction b (p r h) (z h) ∧
        u (r^2 • h) = u 0 + r^2 * (readAt (z h) 0).1) :
    ContDiffAt ℝ ∞ u 0 := by
  have ha (x) : forcing P (readAt b x,0) = 0 := by
    obtain ⟨a,ha⟩ := he x
    rw [ha,frozen_forcing,map_zero]
    change 0 - P (0,entries u 0 + 0) + P (0,entries u 0) = 0
    simp
  have hd (x) (z) : correction (readAt b x,z) = 0 := by
    obtain ⟨a,ha⟩ := he x
    rw [ha,zero_correction]
  have da (x) : HasFDerivAt (fun z => forcing P (readAt b x,z)) (0 : FullJet →L[ℝ] ℝ) 0 := by
    obtain ⟨a,ha⟩ := he x
    rw [ha]
    exact linearized hn a
  have dd (x) : HasFDerivAt (fun z => correction (readAt b x,z)) (0 : FullJet →L[ℝ] FullJet) 0 := by
    simp only [hd]
    exact hasFDerivAt_const _ _
  obtain ⟨U,_,hs,hu⟩ := frozen_branch hb hl b (smooth_forcing hP) smooth_correction
    ha (fun x => hd x 0) da dd
  classical
  let H := fun r => ∃ z : E → SectionSpace β FullJet, Tendsto z (𝓝 0) (𝓝 0) ∧
      ∀ᶠ h in 𝓝 (0:E), Witness (forcing P) correction b (p r h) (z h) ∧
        u (r^2 • h) = u 0 + r^2 * (readAt (z h) 0).1
  let Z := fun r => if hh : H r then hh.choose else 0
  let L : SectionSpace β FullJet →L[ℝ] ℝ := Affine.f0.comp (atPoint (weight β) FullJet ⟨0⟩)
  refine identify (R:=Witness (forcing P) correction b) (z:=Z) hs hu L hp ?_
  filter_upwards [hv] with r hr
  have hh : H r := hr.2
  rw [show Z r = hh.choose from dif_pos hh]
  exact ⟨hr.1,hh.choose_spec⟩

#print axioms regularity_of_witnesses
end PolarVolumes.Spatial
