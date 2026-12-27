import Results.ESpatialDelta
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton


theorem shift_smooth (r : ℝ) (h : E) : ContDiff ℝ 2 (shift r h) := by
  have a : ContDiff ℝ 2 clip := cut.contDiff.smul contDiff_id
  have b : ContDiff ℝ 2 (η : E → ℝ) := η.contDiff
  unfold shift
  fun_prop

theorem shift_eq_affine {r : ℝ} {h x : E} (hx : ‖x‖ ≤ 1/8) :
    shift r h =ᶠ[𝓝 x] affineShift r h := by
  have hy : x ∈ ball (0:E) (1/2) := by rw [mem_ball,dist_zero_right]; linarith
  filter_upwards [isOpen_ball.mem_nhds hy] with y h'
  rw [mem_ball,dist_zero_right] at h'
  rw [shift,clip_eq h'.le,affineShift]
  change r • y + (r^2*η y) • h = r • y + r^2 • (η y • h)
  rw [mul_smul]

theorem entries_eq {x : E} {f g : E → ℝ} (e : f =ᶠ[𝓝 x] g) : entries f x = entries g x := by
  rw [entries,entries,e.eq_of_nhds,e.fderiv_eq,e.fderiv.fderiv_eq]

theorem shift_delta {r : ℝ} (hr : r ≠ 0) {h x : E} {u : E → ℝ}
    (hu : ContDiffAt ℝ 2 u (shift r h x)) (hv : ContDiffAt ℝ 2 u (shift r 0 x)) :
    let a := triple r h (shift r 0 x) (entries η x)
      (entries u (shift r 0 x)) (entries u (shift r h x))
    (r⁻¹ ^ 2) • (entries (u ∘ shift r h) x - entries (u ∘ shift r 0) x) =
      a.2 + correction a := by
  by_cases hx : ‖x‖ ≤ 1/8
  · have he := shift_eq_affine (r:=r) (h:=h) hx
    have he0 := shift_eq_affine (r:=r) (h:=0) hx
    have e : (u ∘ shift r h) =ᶠ[𝓝 x] (u ∘ affineShift r h) := he.fun_comp u
    have e0 : (u ∘ shift r 0) =ᶠ[𝓝 x] (u ∘ affineShift r 0) := he0.fun_comp u
    rw [he.eq_of_nhds] at hu
    rw [he0.eq_of_nhds] at hv
    rw [he0.eq_of_nhds,he.eq_of_nhds,entries_eq e,entries_eq e0]
    exact geom_delta hr hu hv
  have h1 : x ∉ tsupport η := fun a => hx (by simpa using η_supp a)
  have h2 : x ∉ tsupport (fderiv ℝ η) := fun a => h1 (tsupport_fderiv_subset ℝ a)
  have e : shift r h =ᶠ[𝓝 x] shift r 0 := by
    filter_upwards [isClosed_tsupport η |>.isOpen_compl.mem_nhds h1] with y hy
    rw [shift_zero,shift,image_eq_zero_of_notMem_tsupport (show y ∉ tsupport η from hy)]
    simp
  have j : entries η x = 0 := by
    rw [entries,image_eq_zero_of_notMem_tsupport h1,fderiv_of_notMem_tsupport ℝ h1,
      fderiv_of_notMem_tsupport ℝ h2]
    rfl
  rw [entries_eq (e.fun_comp u),e.eq_of_nhds,j]
  ext <;> simp [triple,correction,frame,bend,invS,S]
#print axioms shift_delta
end PolarVolumes.Spatial
