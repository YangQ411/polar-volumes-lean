import Results.FMetricBoundary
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


theorem refRicci_relation (a : LiftDomain v z s) (x : Z)
    (hx : liftPoint a.T a.q₀ x ∈ interior (body v z)) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun t => U.ψ t - b
    let X := translate a.T (tau (coordinate a F x))
    U.q X = liftPoint a.T a.q₀ x ∧ refRicci a F b x = ricci φ₀ U.q X ∧
    refPot a F b x = φ₀ X - dot X a.q₀ := by
  intro U φ₀ X
  have he : U.g (liftPoint a.T a.q₀ x) = X := (dual_relation hv a 0 x hx).1
  have hu : U.q X = liftPoint a.T a.q₀ x := by rw [← he,U.left _ hx]
  refine ⟨hu,?_,?_⟩
  · have hr : ricci φ₀ U.q X = FluxJet.cleared v F z 0 0 b (U.q X) :=
      FluxJet.ricci_cleared height hv _ _ dh dk hd hk b X
    rw [hr,hu]
    rfl
  · rw [← he]
    exact base_relation hv a _ _ dh dk hd height hk b x hx

theorem block_relation (a : LiftDomain v z s) (x : Z) (hx : y x ∈ a.D)
    (hi : liftPoint a.T a.q₀ x ∈ interior (body v z)) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun t => U.ψ t - b
    ∀ (f : Plane → ℝ) (w : Plane → ℝ), ContDiff ℝ ∞ w →
    (∀ y, w (U.q y) = f y - φ₀ y) →
    chartBlock a F b w x = complexHess (model a.T a.q₀ f) (coordinate a F x) := by
  intro U φ₀ f w hw he
  let χ := coordinate a F
  obtain ⟨g,hg⟩ := inverse_exists (genuine hv dk hd U rfl a hx)
  have hsm : ContDiffAt ℝ ∞ (refPot a F b + pull a w) x :=
    (base_smooth hv a _ _ dh dk b x hx).add (pull_smooth a hw).contDiffAt
  change InverseJet (coordinate a F) x g at hg
  rw [chartBlock,actual_eq hg (hsm.of_le (by simp))]
  apply complexHess_congr
  have ht : Tendsto g (𝓝 (χ x)) (𝓝 x) := by
    have ht' := hg.smooth.continuousAt.tendsto
    rw [hg.left.self_of_nhds] at ht'
    exact ht'
  filter_upwards [ht.eventually ((isOpen_interior.preimage (lift_smooth a.T a.q₀).continuous).eventually_mem hi),
    hg.right] with t ht' er
  obtain ⟨hu,_,hb⟩ := refRicci_relation height hv dh dk hd hk b a (g t) ht'
  have heq : coordinate a F (g t) = t := er
  dsimp only at hu hb
  rw [heq] at hu hb
  change refPot a F b (g t) + w (liftPoint a.T a.q₀ (g t)) = _
  rw [hb,← hu,he]
  unfold model
  dsimp only [φ₀,U]
  ring

#print axioms refRicci_relation
#print axioms block_relation
end Expo
end PolarVolumes.LocalLift
