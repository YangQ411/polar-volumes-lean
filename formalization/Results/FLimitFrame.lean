import Results.FMetricRelation
import Results.FLimitMain
import Results.EHermitianChart
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


namespace Expo
open Transverse.Label OpenPath
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z)) (b : ℝ)


theorem limit_frame (a : LiftDomain v z s) (x : Z)
    (hi : liftPoint a.T a.q₀ x ∈ interior (body v z)) (g : Z → Z)
    (hg : InverseJet (coordinate a F) x g)
    (u w : Plane → ℝ) (heu : EqOn u w (body v z)) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun t => U.ψ t - b
    let ζ := coordinate a F x
    complexHess ((refPot a F b + pull a w) ∘ g) ζ =
      complexHess (model a.T a.q₀ (fun y => φ₀ y + u (U.q y))) ζ ∧
    complexHess (refPot a F b ∘ g) ζ = complexHess (model a.T a.q₀ φ₀) ζ := by
  intro U φ₀ ζ
  have ht : Tendsto g (𝓝 ζ) (𝓝 x) := by
    have ht' := hg.smooth.continuousAt.tendsto
    rw [hg.left.self_of_nhds] at ht'
    exact ht'
  have h : ∀ᶠ t in 𝓝 ζ, U.q (translate a.T (tau t)) = liftPoint a.T a.q₀ (g t) ∧
      liftPoint a.T a.q₀ (g t) ∈ body v z ∧
      refPot a F b (g t) = model a.T a.q₀ φ₀ t := by
    filter_upwards [ht.eventually ((isOpen_interior.preimage (lift_smooth a.T a.q₀).continuous).eventually_mem hi),
      hg.right] with t ht' er
    obtain ⟨hu,_,hb⟩ := refRicci_relation height hv dh dk hd hk b a (g t) ht'
    have heq : coordinate a F (g t) = t := er
    dsimp only at hu hb
    rw [heq] at hu hb
    exact ⟨hu,interior_subset ht',hb⟩
  constructor
  · apply complexHess_congr
    filter_upwards [h] with t ht'
    change refPot a F b (g t) + w (liftPoint a.T a.q₀ (g t)) =
      φ₀ (translate a.T (tau t)) + u (U.q (translate a.T (tau t))) - dot (translate a.T (tau t)) a.q₀
    rw [ht'.1, heu ht'.2.1,ht'.2.2]
    unfold model
    ring
  · apply complexHess_congr
    filter_upwards [h] with t ht'
    exact ht'.2.2

#print axioms limit_frame
end Expo
end PolarVolumes.LocalLift
