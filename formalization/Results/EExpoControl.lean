import Results.EExpoR
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}


abbrev Der := Z →L[ℝ] Z
abbrev Hessian := Z →L[ℝ] Der

def invHessian (f : Z → Z) (w : Z) : Hessian := (fderiv ℝ (J f) w).comp (J f w)

lemma inv_hessian_eq {f g : Z → Z} {x : Z} (hg : InverseJet f x g) :
    fderiv ℝ (fderiv ℝ g) (f x) = invHessian f x :=
  ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => hg.second u v

theorem jet_control [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (f : I → Z → Z) (hf : ∀ i x, x ∈ closure (A.U i) → Regular (f i) x) :
    ∃ (L M : Lifted.Field (A.weight α) Der) (B C : Lifted.Field (A.weight α) Hessian),
      ∀ x : A.Site,
        L.val.1 x = fderiv ℝ (f x.i) x.x ∧
        B.val.1 x = fderiv ℝ (fderiv ℝ (f x.i)) x.x ∧
        ∀ g : Z → Z, InverseJet (f x.i) x.x g →
          M.val.1 x = fderiv ℝ g (f x.i x.x) ∧
          C.val.1 x = fderiv ℝ (fderiv ℝ g) (f x.i x.x) := by
  have hg (i : I) (x : Z) (hx : x ∈ closure (A.U i)) :
      ContDiffAt ℝ ∞ (fderiv ℝ (f i)) x := (hf i x hx).1.fderiv_right (by simp)
  have hj (i : I) (x : Z) (hx : x ∈ closure (A.U i)) :
      ContDiffAt ℝ ∞ (J (f i)) x := J_smooth (hf i x hx)
  obtain ⟨L,hL⟩ := H.smooth_field ha hl (fun i => fderiv ℝ (f i))
    (fun i x hx => (hg i x hx).of_le (by simp))
  obtain ⟨M,hM⟩ := H.smooth_field ha hl (fun i => J (f i))
    (fun i x hx => (hj i x hx).of_le (by simp))
  obtain ⟨B,hB⟩ := H.smooth_field ha hl (fun i => fderiv ℝ (fderiv ℝ (f i)))
    (fun i x hx => (hg i x hx).fderiv_right (by simp))
  have hm (i : I) (x : Z) (hx : x ∈ closure (A.U i)) :
      ContDiffAt ℝ ∞ (invHessian (f i)) x :=
    ((hj i x hx).fderiv_right (m:=∞) (by simp)).clm_comp (hj i x hx)
  obtain ⟨C,hC⟩ := H.smooth_field ha hl (fun i => invHessian (f i))
    (fun i x hx => (hm i x hx).of_le (by simp))
  refine ⟨L,M,B,C,fun x => ⟨hL x,hB x,?_⟩⟩
  intro g hg
  exact ⟨(hM x).trans hg.first.symm,(hC x).trans (inv_hessian_eq hg).symm⟩

#print axioms jet_control
end Expo
end PolarVolumes.LocalLift
