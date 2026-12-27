import Results.EBanachTube

noncomputable section
namespace PolarVolumes.LocalLift.Seeley
open Area Transverse Set Filter Input Metric
open scoped Topology ContDiff
set_option maxHeartbeats 1100000
variable {K : Set Plane} {f : Plane → Plane}

/-- The inverse sheet over the interior part of a small ball meets the
interior of the body. It cannot leave it without crossing the boundary. -/
theorem inverse_interior (H : Target K) (hm : MapsTo f (interior K) (interior K))
    (hr : ∀ x ∈ K, f x ∈ interior K → x ∈ interior K)
    {x : Plane} (hx : x ∈ K) (hf : ContinuousAt f x) {g : Plane → Plane}
    (hl : ∀ᶠ y in 𝓝 x, g (f y) = y)
    (hg : ∀ᶠ z in 𝓝 (f x), ContinuousAt g z ∧ f (g z) = z) :
    ∀ᶠ z in 𝓝[interior K] (f x), g z ∈ interior K := by
  obtain ⟨r,hr',hs⟩ := Metric.mem_nhds_iff.mp hg
  let V := ball (f x) r ∩ interior K
  have hc : IsPreconnected V := ((convex_ball _ _).inter H.convex.interior).isPreconnected
  have he : IsPreconnected (g '' V) :=
    hc.image g (fun z hz => (hs hz.1).1.continuousWithinAt)
  have hu : g '' V ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases hy : g z ∈ K
    · exact Or.inl (hr _ hy (by rw [(hs hz.1).2]; exact hz.2))
    · exact Or.inr hy
  have hne : (g '' V ∩ interior K).Nonempty := by
    have hx' : x ∈ closure (interior K) := by rw [interior_dense H]; exact hx
    obtain ⟨y,⟨hy,hy'⟩,hk⟩ := mem_closure_iff_nhds.mp hx' _
      (inter_mem (hf.preimage_mem_nhds (ball_mem_nhds _ hr')) hl)
    exact ⟨y,⟨f y,⟨hy,hm hk⟩,hy'⟩,hk⟩
  have hsub := he.subset_left_of_subset_union isOpen_interior H.compact.isClosed.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hu hne
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (f x) hr'),self_mem_nhdsWithin]
    with z hz hk
  exact hsub ⟨z,⟨hz,hk⟩,rfl⟩

theorem interior_inverse_sheet (H : Target K) (hb : BijOn f (interior K) (interior K))
    (hr : ∀ x ∈ K, f x ∈ interior K → x ∈ interior K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hd : ∀ x ∈ K, 0 < (fderiv ℝ f x).det)
    {x : Plane} (hx : x ∈ K) :
    Tendsto (Function.invFunOn f (interior K)) (𝓝[interior K] (f x)) (𝓝 x) := by
  obtain ⟨d,h⟩ := nonsingular (hf x hx) (hd x hx)
  let e := (hf x hx).toOpenPartialHomeomorph f h (by simp)
  have hs : x ∈ e.source := (hf x hx).mem_toOpenPartialHomeomorph_source h (by simp)
  have ht : f x ∈ e.target := e.map_source hs
  have hi : ∀ᶠ z in 𝓝[interior K] (f x), e.symm z ∈ interior K := by
    apply inverse_interior H hb.mapsTo hr hx (hf x hx).continuousAt
    · exact (e.open_source.eventually_mem hs).mono fun y hy => e.left_inv hy
    · exact (e.open_target.eventually_mem ht).mono fun z hz =>
        ⟨e.symm.continuousAt hz,e.right_inv hz⟩
  have hc : Tendsto e.symm (𝓝[interior K] (f x)) (𝓝 x) := by
    have ha := (e.symm.continuousAt ht).continuousWithinAt (s:=interior K)
    rw [ContinuousWithinAt,show e.symm (f x) = x from e.left_inv hs] at ha
    exact ha
  apply hc.congr'
  filter_upwards [hi,mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds ht)] with z hz ht'
  have h' := hb.injOn.leftInvOn_invFunOn hz
  rw [show f (e.symm z) = z from e.right_inv ht'] at h'
  exact h'.symm

theorem boundary_bijective (H : Target K) (hb : BijOn f (interior K) (interior K))
    (hr : ∀ x ∈ K, f x ∈ interior K → x ∈ interior K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hd : ∀ x ∈ K, 0 < (fderiv ℝ f x).det) :
    BijOn f K K := by
  have hc : ContinuousOn f K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hm : MapsTo f K K := by
    have h := hb.mapsTo.closure_of_continuousOn (by rw [interior_dense H]; exact hc)
    rwa [interior_dense H] at h
  refine ⟨hm,?_,?_⟩
  · intro x hx y hy he
    have : (𝓝[interior K] (f x)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [interior_dense H]; exact hm hx)
    have h₁ := interior_inverse_sheet H hb hr hf hd hx
    have h₂ := interior_inverse_sheet H hb hr hf hd hy
    rw [← he] at h₂
    exact tendsto_nhds_unique h₁ h₂
  · have hsub : interior K ⊆ f '' K := hb.surjOn.trans (image_mono interior_subset)
    have h := closure_minimal hsub (H.compact.image_of_continuousOn hc).isClosed
    rwa [interior_dense H] at h

#print axioms boundary_bijective
end PolarVolumes.LocalLift.Seeley
