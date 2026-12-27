import Results.EBanachTube
import Results.WeightCorrection

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Filter Input Label
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 1650000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
   (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
   (T : Target (body v z)) (k k' : Plane → Plane)
   (dk : ∀ x ∈ body v z, ContDiffAt ℝ ∞ k x)
   (dk' : ∀ x ∈ body v z, ContDiffAt ℝ ∞ k' x)
   (hd : ∀ x ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) x)
   (Y : Plane → Plane) (dY : ∀ x ∈ body v z, ContDiffAt ℝ ∞ Y x)
   (hY : ∀ x ∈ body v z, 0 < jacobian Y x)
   (hb : BijOn Y (interior (body v z)) (interior (body v z)))
   (R : ι → Plane → ℝ)
   (hr : ∀ i x, x ∈ body v z → ContDiffAt ℝ ∞ (R i) x)
   (hp : ∀ i x, x ∈ body v z → 0 < R i x)
   (he : ∀ i x, x ∈ body v z → ℓ v z (Y x) i = ℓ v z x i * R i x)
   (hgrad : ∀ x ∈ interior (body v z), Weight.grad v F z k' (Y x) = Weight.grad v F z k x)

include hv dk dk' dY hb he hgrad in
theorem change_disc_interior (x : Plane) (hx : x ∈ interior (body v z)) :
    Weight.disc v F z (fderiv ℝ k') (Y x) * jacobian Y x =
      Weight.disc v F z (fderiv ℝ k) x * ∏ i, R i x := by
  have hy := hb.mapsTo hx
  have hh : Weight.grad v F z k =ᶠ[𝓝 x] Weight.grad v F z k' ∘ Y :=
    (isOpen_interior.eventually_mem hx).mono fun _ hu => (hgrad _ hu).symm
  have hd₁ := ((Weight.smooth v F z k' hv dk' (Y x) hy).differentiableAt (by simp)).hasFDerivAt
  have hd₂ := ((dY x (interior_subset hx)).differentiableAt (by simp)).hasFDerivAt
  have hd₃ : (Weight.M v F z (fderiv ℝ k) x).det =
      (Weight.M v F z (fderiv ℝ k') (Y x)).det * jacobian Y x := by
    rw [← Weight.hessian v F z k hv dk x hx,← Weight.hessian v F z k' hv dk' (Y x) hy,
      hh.fderiv_eq,(hd₁.comp x hd₂).fderiv]
    change LinearMap.det (((fderiv ℝ (Weight.grad v F z k') (Y x)).toLinearMap).comp
        (fderiv ℝ Y x).toLinearMap) = _
    exact LinearMap.det_comp _ _
  have hl : (∏ i, ℓ v z (Y x) i) = (∏ i, ℓ v z x i) * ∏ i, R i x := by
    simp_rw [fun i => he i x (interior_subset hx),Finset.prod_mul_distrib]
  rw [(Weight.spec v F z _ hv (Y x) hy).2,(Weight.spec v F z _ hv x hx).2,hd₃,hl]
  ring

include hv T dk dk' dY hb hr he hgrad in
theorem change_disc_closed (x : Plane) (hx : x ∈ body v z) :
    Weight.disc v F z (fderiv ℝ k') (Y x) * jacobian Y x =
      Weight.disc v F z (fderiv ℝ k) x * ∏ i, R i x := by
  have hm : MapsTo Y (body v z) (body v z) := by
    have h := hb.mapsTo.closure_of_continuousOn (by
      rw [Seeley.interior_dense T]
      exact fun y hy => (dY y hy).continuousAt.continuousWithinAt)
    rwa [Seeley.interior_dense T] at h
  have hc (l : Plane → Plane) (hl : ∀ y ∈ body v z, ContDiffAt ℝ ∞ l y) :
      ∀ y ∈ body v z, ContinuousAt (Weight.disc v F z (fderiv ℝ l)) y :=
    fun y hy => (Weight.num_cont v F z _ (fun t ht =>
      ((hl t ht).fderiv_right (m:=0) (by simp)).continuousAt) y hy).2
  have hJ : ContinuousAt (jacobian Y) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((dY x hx).fderiv_right (m:=0) (by simp)).continuousAt
  have hP (s : Finset ι) : ContinuousAt (fun t => ∏ i ∈ s, R i t) x := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact continuousAt_const
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (hr i x hx).continuousAt.mul ih
  have hL := ((hc k' dk' _ (hm hx)).comp (dY x hx).continuousAt).mul hJ
  have hR := (hc k dk x hx).mul (hP Finset.univ)
  have hne : (𝓝[interior (body v z)] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [Seeley.interior_dense T]; exact hx)
  apply tendsto_nhds_unique (hL.tendsto.mono_left
    (show 𝓝[interior (body v z)] x ≤ 𝓝 x from nhdsWithin_le_nhds))
  apply (hR.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (change_disc_interior hv k k' dk dk' Y dY hb R he hgrad y hy).symm

include hv T dk dk' hd dY hY hb hr hp he hgrad in
theorem boundary_disc : ∀ x ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k') x := by
  intro x hx
  have hc : ContinuousOn Y (body v z) :=
    fun y hy => (dY y hy).continuousAt.continuousWithinAt
  have hs : interior (body v z) ⊆ Y '' body v z := hb.surjOn.trans (image_mono interior_subset)
  have ht := closure_minimal hs (T.compact.image_of_continuousOn hc).isClosed
  rw [Seeley.interior_dense T] at ht
  obtain ⟨y,hy,rfl⟩ := ht hx
  apply pos_of_mul_pos_left _ (hY y hy).le
  rw [change_disc_closed hv T k k' dk dk' Y dY hb R hr he hgrad y hy]
  exact mul_pos (hd y hy) (Finset.prod_pos fun i _ => hp i y hy)

#check boundary_disc
#print axioms boundary_disc
end PolarVolumes.LocalLift
