import Results.DGeoSpec
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 17000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

variable {k : Plane → Plane} {L M : A.TwoSpace α →L[ℝ] A.ZeroSpace α}

theorem GeometricOperator.unique (hL : GeometricOperator v F z k α L)
    (H : Genuine v z A) (hM : GeometricOperator v F z k α M) : L = M := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lifted.xext
  intro x
  obtain ⟨s,hs,b,hu,hp⟩ := H.1 x.i
  exact (descend_site (L u) x).symm.trans ((hL u x.i b hs hu hp x.x x.hx).trans
    ((hM u x.i b hs hu hp x.x x.hx).symm.trans (descend_site (M u) x)))

theorem GeometricOperator.constant (hL : GeometricOperator v F z k α L)
    (H : Genuine v z A) (a : A.TwoSpace α)
    (he : ∀ x, (A.inclusion α a).val.val.1 x = 1) :
    L a = 0 := by
  apply Lifted.xext
  intro x
  obtain ⟨s,hs,b,hu,hp⟩ := H.1 x.i
  let f := jetValue a ∘ A.proj x.i
  let C := inverseBlock (remainder v F z b.T b.q₀ b.i b.j k)
  have hc (w) (hw : w ∈ A.U x.i) : f w = 1 :=
    (descend_site (A.inclusion α a) ⟨x.i,w,hw⟩).trans (he _)
  have hd (w) (hw : w ∈ A.U x.i) : fderiv ℝ f w = 0 := by
    have eq : f =ᶠ[𝓝 w] (fun _ => 1) :=
      ((A.op x.i).eventually_mem hw).mono hc
    rw [eq.fderiv_eq]; simp
  have hf (i : Idx) : Sobolev.flux C f i =ᶠ[𝓝 x.x] (fun _ => 0) := by
    filter_upwards [(A.op x.i).mem_nhds x.hx] with w hw
    simp [Sobolev.flux,realGrad,hd w hw,Matrix.mulVec,dotProduct]
  refine (descend_site (L a) x).symm.trans ((hL a x.i b hs hu hp x.x x.hx).trans ?_)
  change divergence C f x.x = 0
  exact Finset.sum_eq_zero fun i _ => by rw [realGrad,(hf i).fderiv_eq];simp

#print axioms GeometricOperator.unique
#print axioms GeometricOperator.constant
end PolarVolumes.LocalLift
