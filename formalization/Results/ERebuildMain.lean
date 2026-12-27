import Results.ERebuildGradient
import Results.ERebuildRegular
import Results.EBanachInverse
import Results.EBanachClear
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

open Rebuild Transverse.Label

variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : Target (body v z))

def Reconstructed (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : Target (body v z)) (f : Plane → ℝ) (p : Plane → Plane) : Prop :=
  ∃ (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y),
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.compact
    U.ψ = f ∧ U.q = p

theorem rebuild
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (b : ℝ) (u : Plane → ℝ) (hu : ContDiff ℝ ∞ u)
    (Y : Plane → Plane) (dY : ∀ x ∈ body v z, ContDiffAt ℝ ∞ Y x)
    (hY : ∀ x ∈ body v z, 0 < jacobian Y x)
    (R : ι → Plane → ℝ)
    (hr : ∀ i x, x ∈ body v z → ContDiffAt ℝ ∞ (R i) x)
    (he : ∀ i x, x ∈ body v z → ℓ v z (Y x) i = ℓ v z x i * R i x) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.compact
    let f := fun x => U.ψ x - b + u (U.q x)
    let p := Y ∘ U.q
    Primal (body v z) f p → Reconstructed height hv T f p := by
  intro U f p P
  have hb : BijOn Y (interior (body v z)) (interior (body v z)) := by
    have heq : Y '' interior (body v z) = interior (body v z) := by
      conv_lhs => rw [← U.image,← Set.range_comp]
      exact P.image T
    refine ⟨mapsTo_iff_image_subset.mpr heq.le,?_,heq.ge⟩
    intro x hx y hy e
    have he' : p (U.g x) = p (U.g y) := by
      change Y (U.q _) = Y (U.q _)
      rw [U.left x hx,U.left y hy,e]
    exact (U.left x hx).symm.trans ((congrArg U.q (P.injective he')).trans (U.left y hy))
  have hp (i : ι) (x) (hx : x ∈ interior (body v z)) : 0 < R i x := by
    have hl := signs v F z hv (hb.mapsTo hx) i
    rw [he i x (interior_subset hx)] at hl
    exact pos_of_mul_pos_right hl (signs v F z hv hx i).le
  obtain ⟨hK,hpos,G,dG,hl,hright⟩ := boundary_inverse hv T dY hY hb hr he hp
  have hm : MapsTo G (body v z) (body v z) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hK.surjOn hx
    rwa [hl hy]
  have hi : MapsTo G (interior (body v z)) (interior (body v z)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hb.surjOn hx
    rwa [hl (interior_subset hy)]
  let l := newPot v F z h k G R b u
  let k' := newGrad F z k G R
  have hs (x) (hx : x ∈ body v z) := smooth_correction v F z k G R b u
    (dk _ (hm hx)) (dG _ hx) (fun i => hr i _ (hm hx)) (fun i => hpos i _ (hm hx)) hu
  have dk' : ∀ x ∈ body v z, ContDiffAt ℝ ∞ k' x := fun x hx => (hs x hx).1
  have hv' (x) (hx : x ∈ interior (body v z)) := new_value hv h k G R b u x hx (hi hx)
    (fun i => hpos i _ (hm (interior_subset hx)))
    (fun i => by rw [← he i _ (hm (interior_subset hx)),hright (interior_subset hx)])
  have hgrad (x) (hx : x ∈ interior (body v z)) :
      Weight.grad v F z k' (Y x) = Weight.grad v F z k x := by
    rw [show Weight.grad v F z k' (Y x) = _ from (hv' _ (hb.mapsTo hx)).1,hl (interior_subset hx)]
  have hd' := boundary_disc hv T k k' dk dk' hd Y dY hY hb R hr hpos he hgrad
  have hq (x) (hx : x ∈ interior (body v z)) : U.q (Weight.grad v F z k' x) = G x := by
    rw [(hv' x hx).1]; exact U.left _ (hi hx)
  have hv'' (x) (hx : x ∈ interior (body v z)) : Weight.potential v z l x =
      dot (Weight.grad v F z k' x) x - f (Weight.grad v F z k' x) := by
    unfold f Barrier.ψ
    rw [hq x hx,(hv' x hx).1]
    exact (hv' x hx).2
  have dl : ∀ x ∈ body v z, HasFDerivAt l (cot (k' x)) x :=
    transfer T h k G (Rebuild.remainder v F z k G R b u) k' dh (fun x hx => (dk x hx).continuousAt)
      hm dG (fun x hx => (hs x hx).2) (fun x hx => (dk' x hx).continuousAt)
      (correction_gradient hv P l k' (fun x hx => by
        change Y (U.q _) = x
        rw [hq x hx,hright (interior_subset hx)]) hv'' dk')
  refine ⟨l,k',dl,dk',hd',?_⟩
  intro V
  have hg (x) : V.g (p x) = x := (hgrad _ (U.mem x)).trans (U.right x)
  have hq' (x) : V.q x = p x :=
    V.inj (V.mem x) (hb.mapsTo (U.mem x)) ((V.right x).trans (hg x).symm)
  refine ⟨?_,funext hq'⟩
  funext x
  have heq : V.u (V.q x) = dot (V.g (V.q x)) (V.q x) - f (V.g (V.q x)) :=
    hv'' _ (V.mem x)
  rw [Barrier.ψ,heq,V.right]
  ring

#print axioms rebuild
end PolarVolumes.LocalLift
