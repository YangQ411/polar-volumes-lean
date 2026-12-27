import Results.EGeoRefOrigin
import Results.EGeoRefGlue
import Results.EGeoRefImplicit
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}


theorem first_barrier [Finite I] (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : Target (body v z))
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk₀ : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (b₀ : ℝ) (k : Plane → Plane) (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1) :
    let B := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk₀ hd height T.compact
    ∃ R : A.ZeroSpace α, ChartSmooth R ∧ ∀ q ∈ interior (body v z),
      descend R q = ricci (fun x => B.ψ x - b₀) B.q (Reference.g v F z q + k q) := by
  intro B
  have hB : B.g = Reference.g v F z := by
    change Weight.grad v F z (fun _ => 0) = Reference.g v F z
    funext p
    simp [Weight.grad]
  let f (y : Plane) := B.q (B.g y + k y)
  have hstep (x : Plane) (hx : x ∈ body v z) : localExt (body v z) f x :=
    shift_finite B (fun _ hy => local_move hv hd B hB hy) k hx (dk x hx)
  obtain ⟨t,ht,hm,hs⟩ := glue B f hstep (fun _ _ => interior_subset (B.mem _))
  let r := cleared v F z 0 0 b₀ ∘ t
  have hr (i : I) (x : Z4) (hx : x ∈ closure (A.U i)) :
      ContDiffAt ℝ ∞ (r ∘ A.proj i) x := by
    obtain ⟨hu,hw⟩ := chart_mem H i x hx
    obtain ⟨P,hP,eP⟩ := hs _ hw.self_of_nhds
    have he : t (A.proj i x) = P (A.proj i x) := eP.self_of_nhds hw.self_of_nhds
    have hb : P (A.proj i x) ∈ body v z := by rw [← he]; exact hm hw.self_of_nhds
    apply (((base_smooth (hd _ hb) b₀).comp _ hP).comp x hu.contDiffAt).congr_of_eventuallyEq
    filter_upwards [hw,hu.continuous.continuousAt.eventually eP] with w hw' ew
    exact congrArg (cleared v F z 0 0 b₀) (ew hw')
  obtain ⟨R,hR,eR⟩ := smooth_reference H ha hl r hr
  refine ⟨R,hR,fun q hq => ?_⟩
  rw [eR _ (interior_subset hq),show r q = cleared v F z 0 0 b₀ (t q) from rfl,ht hq]
  unfold f
  rw [hB]
  exact (ricci_cleared height hv _ _ dh dk₀ hd T.compact b₀ _).symm

theorem first_field [Finite I] (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : Target (body v z))
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (b₀ : ℝ) (k : Plane → Plane) (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1) :
    let B := Reference.barrier v F z T height hv
    ∃ R : A.ZeroSpace α, ChartSmooth R ∧ ∀ q ∈ interior (body v z),
      descend R q = ricci (fun x => B.ψ x - b₀) B.q (Reference.g v F z q + k q) := by
  intro B
  have dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y := by
    have h₀ : cot 0 = 0 := map_zero cotL
    rw [h₀]
    exact fun y _ => hasFDerivAt_const _ _
  have dk₀ : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y :=
    fun _ _ => contDiffAt_const
  obtain ⟨R,hR,eR⟩ := first_barrier height hv T dh dk₀ hd b₀ k dk H ha hl
  obtain ⟨eq,ep⟩ := ref_origin height hv T dh dk₀ hd
  refine ⟨R,hR,fun q hq => ?_⟩
  rw [eR _ hq,eq,ep]

#print axioms first_barrier
#print axioms first_field
end FluxJet
end PolarVolumes.LocalLift
