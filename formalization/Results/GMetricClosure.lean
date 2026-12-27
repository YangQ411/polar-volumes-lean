import Results.GMetricVolume
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000


namespace Expo
open OpenPath
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z)) (b : ℝ)



include hv height dh dk hd hk in
theorem closed_volume_II (a : LiftDomain v z s) (hs : IsOpen s) :
    ∀ x ∈ closure (domain a.T a.q₀ s),
      Real.log (determinant (basic a F 0 0 b x)) + refRicci a F b x =
        Real.log ((linearPart a.T).det ^ 2 * 9) - 3 * refPot a F b x := by
  let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
  let L := closure (domain a.T a.q₀ s)
  have hG (x : Z) (hx : x ∈ L) : SmoothBlock (basic a F 0 0 b) x :=
    basic_smooth hv _ _ dh dk hd b a x (a.valid hx) U rfl
  have hdet : ContinuousOn (fun x => Real.log (determinant (basic a F 0 0 b x))) L :=
    fun x hx => ((hG x hx).det.log (basic_closed hv _ _ dh dk hd height hk b a hs x hx).2.2.ne').continuousAt.continuousWithinAt
  have hρ : ContinuousOn (refRicci a F b) L :=
    fun x hx => (refRicci_smooth dh dk hd b a (a.valid hx)).continuousAt.continuousWithinAt
  have hφ : ContinuousOn (refPot a F b) L :=
    fun x hx => (base_smooth hv a _ _ dh dk b x (a.valid hx)).continuousAt.continuousWithinAt
  intro x hx
  exact from_interior a hs U _ _ (hdet.add hρ)
    (continuousOn_const.sub (continuousOn_const.mul hφ))
    (fun x hx hi => interior_volume_II height hv dh dk hd hk b a x (a.valid (subset_closure hx)) hi) hx

include hv height dh dk hd hk in
theorem chart_volume_II (a : LiftDomain v z s) (hs : IsOpen s) (g : Z → Z) (ζ : Z)
    (hw : g ζ ∈ domain a.T a.q₀ s) (hχ : coordinate a F (g ζ) = ζ)
    (hg : InverseJet (coordinate a F) (g ζ) g) :
    Real.log (determinant (complexHess (refPot a F b ∘ g) ζ)) + (refRicci a F b ∘ g) ζ =
      Real.log ((linearPart a.T).det ^ 2 * 9) - 3 * (refPot a F b ∘ g) ζ := by
  have hs' : ContDiffAt ℝ 2 (refPot a F b) (g ζ) :=
    (base_smooth hv a _ _ dh dk b _ (a.valid (subset_closure hw))).of_le (by simp)
  have eq := actual_eq hg hs'
  rw [hχ] at eq
  rw [← eq]
  exact closed_volume_II height hv dh dk hd hk b a hs _ (subset_closure hw)

#print axioms closed_volume_II
#print axioms chart_volume_II
end Expo
end PolarVolumes.LocalLift
