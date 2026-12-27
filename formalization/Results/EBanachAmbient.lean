import Results.ERebuildMain
import Results.EBanachDescent

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter Input
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

theorem correction_on {K : Set Plane} (T : Target K)
    {h : Plane → ℝ} {k : Plane → Plane}
    (dh : ∀ x ∈ K, HasFDerivAt h (cot (k x)) x)
    (dk : ∀ x ∈ K, ContDiffAt ℝ ∞ k x) : ContDiffOn ℝ ∞ h K := by
  have hU := uniqueDiffOn_convex T.convex ⟨0,T.inside⟩
  have hc : ContDiffOn ℝ ∞ (cotL ∘ k) K := fun x hx =>
    (cotL.contDiff.contDiffAt.comp x (dk x hx)).contDiffWithinAt
  apply contDiffOn_infty.mpr
  intro n
  cases n with
  | zero =>
    have h0 : ContinuousOn h K := fun x hx => (dh x hx).continuousAt.continuousWithinAt
    simpa using h0
  | succ n =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hU]
    refine ⟨fun x hx => (dh x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (hc.of_le (by simp)).congr fun x hx =>
      (dh x hx).hasFDerivWithinAt.fderivWithin (hU x hx)

/-- Global smooth representative of the reconstructed correction preserving
its prescribed derivative on every stratum of the closed target. -/
theorem Reconstructed.ambient {ι I : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {height : ∀ i, (v i).2.2 = 1}
    {hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2}
    {T : Target (body v z)} {f : Plane → ℝ} {p : Plane → Plane}
    (r : Reconstructed height hv T f p) (H : Genuine v z A) :
    ∃ (h : Plane → ℝ) (k : Plane → Plane)
      (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
      (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
      (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y),
      let U := Weight.asBarrier v F z h k hv dh dk hd height T.compact
      U.ψ = f ∧ U.q = p ∧ ∃ h' : Plane → ℝ, ContDiff ℝ ∞ h' ∧ EqOn h' h (body v z) ∧
        ∀ x ∈ body v z, HasFDerivAt h' (cot (k x)) x := by
  obtain ⟨h,k,dh,dk,hd,he,hq⟩ := r
  have hc := correction_on T dh dk
  have hu (i : I) : ContDiffOn ℝ ∞ (h ∘ A.proj i) (A.U i) := by
    have hm : MapsTo (A.proj i) (A.U i) (body v z) := by
      intro x hx
      rw [← H.2]
      exact ⟨⟨i,x,hx⟩,rfl⟩
    obtain ⟨s,_,d,_,hp⟩ := H.1 i
    have hh : ContDiff ℝ ∞ (A.proj i) := by
      rw [hp]
      exact Sobolev.lift_smooth _ _
    exact hc.comp hh.contDiffOn hm
  obtain ⟨g,hg,heq⟩ := H.smooth_extension hu
  refine ⟨h,k,dh,dk,hd,he,hq,g,hg,heq,?_⟩
  intro x hx
  have hU := uniqueDiffOn_convex T.convex ⟨0,T.inside⟩ x hx
  have h' := (hg.differentiable (by simp) x).hasFDerivAt
  apply h'.congr_fderiv
  exact ((h'.hasFDerivWithinAt.congr' heq.symm hx).fderivWithin hU).symm.trans
    ((dh x hx).hasFDerivWithinAt.fderivWithin hU)

#print axioms Reconstructed.ambient
end PolarVolumes.LocalLift
