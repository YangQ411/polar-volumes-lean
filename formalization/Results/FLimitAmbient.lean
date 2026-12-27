import Results.EPathForce
import Results.ERebuildMove
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀)
    (H : Genuine v z A)


open FluxJet

include H in
theorem ambient_transport {f : Plane → Plane}
    (hs : ∀ x ∈ body v z, ∃ g : Plane → Plane, ContDiffAt ℝ ∞ g x ∧
      ∀ᶠ y in 𝓝 x, y ∈ body v z → f y = g y) :
    ∃ t : Plane → Plane, ContDiff ℝ ∞ t ∧ EqOn t f (body v z) := by
  have hu (j : Fin 2) (i : I) :
      ContDiffOn ℝ ∞ ((fun x => f x j) ∘ A.proj i) (A.U i) := by
    intro x hx
    obtain ⟨hp,hm⟩ := chart_mem H i x (subset_closure hx)
    obtain ⟨g,hg,he⟩ := hs _ hm.self_of_nhds
    apply ContDiffAt.contDiffWithinAt
    apply ((contDiffAt_pi.mp hg j).comp x hp.contDiffAt).congr_of_eventuallyEq
    filter_upwards [hm,hp.continuous.continuousAt.eventually he] with y hy hh
    exact congrFun (hh hy) j
  choose u h e using fun j => H.smooth_extension (hu j)
  exact ⟨fun x j => u j x,contDiff_pi.mpr h,fun y hy => funext fun j => e j hy⟩

include hv H in
theorem entropy_transport
    (B U : Barrier (body v z)) (hB : B.g = Reference.g v F z)
    (hd : ∀ y ∈ body v z, refRegular v F z y)
    (k : Plane → Plane) (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hg : U.g = Weight.grad v F z k) :
    ∃ t : Plane → Plane, ContDiff ℝ ∞ t ∧ ∀ x, t (U.q x) = B.q x := by
  let f (y) := B.q (B.g y + k y)
  have hstep (x : Plane) (hx : x ∈ body v z) : localExt (body v z) f x :=
    shift_finite B (fun _ hy => local_move hv hd B hB hy) k hx (dk x hx)
  obtain ⟨t,ht,_,hs⟩ := glue B f hstep (fun _ _ => interior_subset (B.mem _))
  obtain ⟨a,ha,he⟩ := ambient_transport H hs
  refine ⟨a,ha,fun x => ?_⟩
  have hg' := U.right x
  rw [hg] at hg'
  rw [he (interior_subset (U.mem x)),ht (U.mem x)]
  unfold f
  rw [hB]
  exact congrArg B.q hg'

include H in
theorem ambient_ricci
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z)) (b : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    ∃ r : Plane → ℝ, ContDiff ℝ ∞ r ∧
      ∀ x, r (U.q x) = ricci (fun y => U.ψ y - b) U.q x := by
  intro U
  obtain ⟨r,hr,he⟩ := H.smooth_extension
    (f:=cleared v F z h k b) (fun i x hx =>
      (cleared_lift h k dh dk hd H b i x (subset_closure hx)).contDiffWithinAt)
  refine ⟨r,hr,fun x => ?_⟩
  rw [he (interior_subset (U.mem x))]
  exact (ricci_cleared height hv h k dh dk hd hk b x).symm

#print axioms ambient_transport
#print axioms entropy_transport
#print axioms ambient_ricci
end PolarVolumes.LocalLift
