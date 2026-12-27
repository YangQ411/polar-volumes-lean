import Results.ESpatialPair
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

variable {H X : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem identify {U : H → X} {R : H → X → Prop}
    (hs : ∀ᶠ y in 𝓝 (0:H), ContDiffAt ℝ ∞ U y)
    (hu : ∀ᶠ t in 𝓝 (0:H × X), R t.1 t.2 → t.2 = U t.1)
    {p : ℝ → E → H} {z : ℝ → E → X} {u : E → ℝ} (L : X →L[ℝ] ℝ)
    (hp : Tendsto (fun r => p r 0) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hv : ∀ᶠ r in 𝓝[>] (0:ℝ), ContDiffAt ℝ ∞ (p r) 0 ∧ Tendsto (z r) (𝓝 0) (𝓝 0) ∧
      ∀ᶠ h in 𝓝 (0:E), R (p r h) (z r h) ∧ u (r^2 • h) = u 0 + r^2 * L (z r h)) :
    ContDiffAt ℝ ∞ u 0 := by
  have h0 : Tendsto (fun r => (p r 0,(0:X))) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    hp.prodMk_nhds tendsto_const_nhds
  obtain ⟨r,hr,h1,h2,h3⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((hp.eventually hs).and ((h0.eventually hu.eventually_nhds).and hv))).exists
  have hpos : 0 < r := hr
  obtain ⟨h4,h5,h6⟩ := h3
  have hi : Tendsto (fun h : E => (r^2)⁻¹ • h) (𝓝 0) (𝓝 0) := by
    have hvv : ContinuousAt (fun h : E => (r^2)⁻¹ • h) 0 := by fun_prop
    simpa using hvv.tendsto
  have hz : ContDiffAt ℝ ∞ (fun h => u 0 + r^2 * L (U (p r h))) 0 :=
    contDiffAt_const.add (contDiffAt_const.mul (L.contDiff.contDiffAt.comp _ (h1.comp _ h4)))
  have hz' : ContDiffAt ℝ ∞ (fun h => u 0 + r^2 * L (U (p r ((r^2)⁻¹ • h)))) 0 :=
    (show ContDiffAt ℝ ∞ (fun h => u 0 + r^2 * L (U (p r h))) ((r^2)⁻¹ • (0:E))
      by simpa using hz).comp _ (show ContDiffAt ℝ ∞ (fun h : E => (r^2)⁻¹ • h) 0 by fun_prop)
  have ht : Tendsto (fun h => (p r h,z r h)) (𝓝 0) (𝓝 (p r 0,0)) :=
    h4.continuousAt.tendsto.prodMk_nhds h5
  apply hz'.congr_of_eventuallyEq
  filter_upwards [hi.eventually (h6.and (ht.eventually h2))] with x hx
  have eq := hx.1.2
  rw [smul_inv_smul₀ (show (r:ℝ)^2 ≠ 0 by positivity)] at eq
  exact eq.trans (by rw [show z r ((r^2)⁻¹ • x) = _ from hx.2 hx.1.1])
#print axioms identify
end PolarVolumes.Spatial
