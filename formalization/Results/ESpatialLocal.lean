import Results.ESpatialExtension
import Results.ESpatialParameters
import Results.ESpatialIncrements
import Results.ESpatialWitness
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

/-- Full spatial bootstrap at a normalized elliptic jet. The translated solutions are
compared in an unrestricted four-dimensional chart and a smaller Hölder exponent. -/
theorem local_regular {u : E → ℝ} {P : E × FullJet → ℝ}
    (hP : ∀ᶠ z in 𝓝 (0,entries u 0), ContDiffAt ℝ ∞ P z)
    (hn : Normalized P (entries u 0))
    (hu : ∀ᶠ x in 𝓝 (0:E), ContDiffAt ℝ 2 u x ∧ P (x,entries u x) = 0)
    (hf : ∃ α M : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ M ∧ ∃ B ∈ 𝓝 (0:E),
      ∀ x ∈ B, ∀ y ∈ B, ‖entries u x - entries u y‖ ≤ M * dist x y ^ α) :
    ContDiffAt ℝ ∞ u 0 := by
  obtain ⟨Q,hQ,e⟩ := globalize hP
  obtain ⟨α,M,hα,hl,hm,B,hB,hf⟩ := hf
  let C := B ∩ {x | ContDiffAt ℝ 2 u x ∧ Q (x,entries u x) = 0}
  have hC : C ∈ 𝓝 (0:E) := inter_mem hB (equation_global e hu)
  have hβ := half_pos hα
  have he := half_lt_self hα
  have hβl := he.trans hl
  obtain ⟨d,td,vd,vz⟩ := increments (J:=entries u) hβ he hm hC
    (fun x hx y hy => hf x hx.1 y hy.1)
  obtain ⟨b,p,vb,tp,sp,vp⟩ := parameter_fields (J:=entries u) hβ hβl td vd
  apply regularity_of_witnesses hβ hβl b hQ (normalize_global e hn)
    (fun x => ⟨_,vb x⟩) tp
  filter_upwards [vp,vz,self_mem_nhdsWithin] with r hr hz hpos
  obtain ⟨h₀,z,tz,hz⟩ := hz
  refine ⟨(sp r).contDiffAt,z,tz,?_⟩
  filter_upwards [hz] with h hh
  exact translated_witness (P:=Q) (u:=u) (B:=C) (show 0 < r from hpos).ne'
    (fun _ hx => hx.2) hh.1 h₀ (hr h) hh.2

#print axioms local_regular
end PolarVolumes.Spatial
