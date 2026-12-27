import Results.ESpatialTransport
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton


theorem globalize {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {P : Y → ℝ} {x : Y} (hP : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ P y) :
    ∃ Q : Y → ℝ, ContDiff ℝ ∞ Q ∧ Q =ᶠ[𝓝 x] P := by
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hP
  let φ : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun y => φ y * P y,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases h : y ∈ tsupport φ
    · rw [φ.tsupport_eq] at h
      have d : ContDiff ℝ ∞ (φ : Y → ℝ) := φ.contDiff
      exact d.contDiffAt.mul (he h)
    apply (show ContDiffAt ℝ ∞ (fun _ : Y => (0:ℝ)) y from contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h] with z hz
    rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport φ from hz),zero_mul]
  filter_upwards [φ.eventuallyEq_one] with z hz
  rw [hz]; exact one_mul _

theorem normalize_global {P Q : E × FullJet → ℝ} {u : E → ℝ}
    (e : Q =ᶠ[𝓝 (0,entries u 0)] P) (hn : Normalized P (entries u 0)) :
    Normalized Q (entries u 0) := by
  let F := fun z : FullJet => ((0:E),entries u 0 + (0,0,z.2.2))
  have h : Tendsto F (𝓝 0) (𝓝 (0,entries u 0)) := by
    have hc : ContinuousAt F 0 := by unfold F; fun_prop
    have e0 : F 0 = (0,entries u 0) := congrArg (fun z => ((0:E),z)) (add_zero (entries u 0))
    exact e0 ▸ hc.tendsto
  exact hn.congr_of_eventuallyEq (e.comp_tendsto h)

theorem equation_global {P Q : E × FullJet → ℝ} {u : E → ℝ}
    (e : Q =ᶠ[𝓝 (0,entries u 0)] P)
    (hu : ∀ᶠ x in 𝓝 (0:E), ContDiffAt ℝ 2 u x ∧ P (x,entries u x) = 0) :
    ∀ᶠ x in 𝓝 (0:E), ContDiffAt ℝ 2 u x ∧ Q (x,entries u x) = 0 := by
  have d := hu.self_of_nhds.1
  have d' := d.fderiv_right (m:=1) (by norm_num)
  have d'' := d'.fderiv_right (m:=0) (by norm_num)
  have c : ContinuousAt (entries u) 0 :=
    d.continuousAt.prodMk_nhds (d'.continuousAt.prodMk_nhds d''.continuousAt)
  have t : Tendsto (fun x => (x,entries u x)) (𝓝 (0:E)) (𝓝 (0,entries u 0)) :=
    tendsto_id.prodMk_nhds c.tendsto
  filter_upwards [hu,e.comp_tendsto t] with x hx ex
  exact ⟨hx.1,ex.trans hx.2⟩
#print axioms globalize
#print axioms normalize_global
#print axioms equation_global
end PolarVolumes.Spatial
