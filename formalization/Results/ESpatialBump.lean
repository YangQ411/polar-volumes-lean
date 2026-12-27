import Results.ESpatialInstances
import Results.ESpatialConvergence
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

def η : ContDiffBump (0 : E) := ⟨1/16,1/8,by norm_num,by norm_num⟩
def clip (x : E) := cut x • x
theorem clip_eq {x : E} (hx : ‖x‖ ≤ 1/2) : clip x = x := by
  have hc : cut x = 1 := cut.one_of_mem_closedBall (by simpa [cut] using hx)
  rw [clip,hc,one_smul]

theorem η_zero : η 0 = 1 := η.one_of_mem_closedBall (mem_closedBall_self η.rIn_pos.le)
theorem η_supp : tsupport η ⊆ closedBall 0 (1/8) := by
  rw [η.tsupport_eq]
  exact Subset.rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {β : ℝ}

theorem compact_bound {f : E → V} (h : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ Held 1 C f ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
  obtain ⟨A,ha⟩ := k.exists_bound_of_continuous h.continuous
  obtain ⟨D,hd⟩ := (k.fderiv ℝ).exists_bound_of_continuous (h.fderiv_right (m:=1) (by simp)).continuous
  refine ⟨max A D, (norm_nonneg (f 0)).trans ((ha 0).trans (le_max_left _ _)),
    ⟨fun x => (ha x).trans (le_max_left _ _),?_⟩,fun x => (hd x).trans (le_max_right _ _)⟩
  intro x y
  rw [Real.rpow_one, dist_eq_norm]
  exact (convex_univ (𝕜:=ℝ) (E:=E)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.differentiable (by simp) x) (fun x _ => (hd x).trans (le_max_right A D))
    (mem_univ y) (mem_univ x)

theorem clip_control : ∃ C : ℝ, 0 ≤ C ∧ Held 1 C clip := by
  have k : HasCompactSupport clip := cut.hasCompactSupport.smul_right
  obtain ⟨C,h,e,_⟩ := compact_bound (f:=clip) (cut.contDiff.smul contDiff_id) k
  exact ⟨C,h,e⟩
theorem η_control : ∃ C : ℝ, 0 ≤ C ∧ Held 1 C η := by
  obtain ⟨C,h,e,_⟩ := compact_bound η.contDiff η.hasCompactSupport
  exact ⟨C,h,e⟩
theorem smooth_section (hb : 0 < β) (hl : β < 1)
    {f : E → V} (h : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    ∃ u : SectionSpace β V, ∀ x, readAt u x = f x := by
  obtain ⟨C,hc,a,b⟩ := compact_bound h k
  have H : Held β (2*C) f :=
    ⟨fun x => (a.1 x).trans (by linarith),lower_bound hb hl hc (h.differentiable (by simp)) a.1 b⟩
  obtain ⟨u,_,hu⟩ := held_field (by positivity) H
  exact ⟨u,fun x => hu ⟨x⟩⟩

theorem cutoff_section (hb : 0 < β) (hl : β < 1) :
    ∃ u : SectionSpace β FullJet, ∀ x, readAt u x = entries η x := by
  have d : ContDiff ℝ ∞ (η : E → ℝ) := η.contDiff
  have c : ContDiff ℝ ∞ (fderiv ℝ η) := d.fderiv_right (by simp)
  have e : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ η)) := c.fderiv_right (by simp)
  apply smooth_section hb hl (d.prodMk (c.prodMk e))
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (1/8))
  intro x hx
  by_contra h
  have h1 : x ∉ tsupport η := fun a => h (η_supp a)
  have h2 : x ∉ tsupport (fderiv ℝ η) := fun a => h1 (tsupport_fderiv_subset ℝ a)
  apply hx
  change entries η x = 0
  rw [entries,image_eq_zero_of_notMem_tsupport h1,fderiv_of_notMem_tsupport ℝ h1,
    fderiv_of_notMem_tsupport ℝ h2]
  rfl
#print axioms cutoff_section
end PolarVolumes.Spatial
