import Results.ESpatialPair
import Results.ESpatialCompact
import Results.PerturbCut
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

variable {β : ℝ}

theorem cutoff_response (hb : 0 < β) (hl : β < 1) :
    ∃ N : Source β →L[ℝ] SectionSpace β FullJet, ∀ q x,
      readAt (N q) x = taper x • entries (solve q) x := by
  obtain ⟨L,hL⟩ := response_exists hb hl
  have h (q : SectionSpace β FullJet) : ∃ u : SectionSpace β FullJet, ‖u‖ ≤ 9 * ‖q‖ ∧
      ∀ x : E, readAt u x = taper x • readAt q x := by
    obtain ⟨c,d⟩ := read_bound q
    obtain ⟨i,j⟩ := taper_bound _ hb hl (norm_nonneg q) (fun x _ => c x) (fun x y _ _ => d x y)
    have T : Held β (9*‖q‖) (fun x => taper x • readAt q x) :=
      ⟨fun x => (i x).trans (by linarith [norm_nonneg q]),j⟩
    obtain ⟨u,hu,he⟩ := held_field (by positivity) T
    exact ⟨u,hu,fun x => he ⟨x⟩⟩
  choose Q b v using h
  have s (u v' : SectionSpace β FullJet) : Q (u-v') = Q u - Q v' := by
    apply sections_ext
    intro x
    change readAt _ x = readAt (Q u) x - readAt (Q v') x
    rw [v,v,v]
    exact smul_sub (taper x) (readAt u x) (readAt v' x)
  obtain ⟨N,hN⟩ := linear_of_sub Q 9 s b
  refine ⟨N.comp L,fun q x => ?_⟩
  rw [ContinuousLinearMap.comp_apply,hN,v]
  exact congrArg (taper x • ·) (hL q ⟨x⟩)

theorem localized_entries {g : E → ℝ} (hg : ContDiff ℝ 2 g) (hu : tsupport g ⊆ closedBall 0 (1/8))
    (x : E) :
    taper x • entries (localized (lap g)) x = entries g x := by
  have hs : tsupport g ⊆ closedBall 0 (1/4) := hu.trans (closedBall_subset_closedBall (by norm_num))
  by_cases h : ‖x‖ < 1/4
  · have h1 : localized (lap g) =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball (0:E) (1/4) by simpa using h)] with y hy
      rw [mem_ball,dist_zero_right] at hy
      exact compact_reproduce hg hs hy.le
    have e : entries (localized (lap g)) x = entries g x := by
      rw [entries,entries,h1.eq_of_nhds,h1.fderiv_eq,h1.fderiv.fderiv_eq]
    rw [e]
    by_cases hc : ‖x‖ ≤ 1/8
    · rw [taper_eq hc,one_smul]
    have hn : x ∉ tsupport g := fun h => hc (by simpa using hu h)
    have hn' : x ∉ tsupport (fderiv ℝ g) := fun h => hn (tsupport_fderiv_subset ℝ h)
    rw [entries,image_eq_zero_of_notMem_tsupport hn,fderiv_of_notMem_tsupport ℝ hn,
      fderiv_of_notMem_tsupport ℝ hn']
    ext <;> simp
  have hn : x ∉ tsupport g := fun hx => h (lt_of_le_of_lt (show ‖x‖ ≤ 1/8 by simpa using hu hx) (by norm_num))
  have hn' : x ∉ tsupport (fderiv ℝ g) := fun hh => hn (tsupport_fderiv_subset ℝ hh)
  rw [taper_zero (not_lt.mp h)]
  rw [entries,entries,image_eq_zero_of_notMem_tsupport hn,
    fderiv_of_notMem_tsupport ℝ hn,fderiv_of_notMem_tsupport ℝ hn']
  ext <;> simp

#print axioms cutoff_response
#print axioms localized_entries
end PolarVolumes.Spatial
