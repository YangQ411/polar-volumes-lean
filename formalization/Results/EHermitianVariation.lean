import Results.EExpoBridge
import Results.EBranchStatement
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

namespace Expo
open OpenPath

lemma complex_add {u v : Z → ℝ} {x : Z}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    complexHess (fun z => u z + v z) x = plus (complexHess u x) (complexHess v x) := by
  have he : fderiv ℝ (fun z => u z + v z) =ᶠ[𝓝 x] (fun z => fderiv ℝ u z + fderiv ℝ v z) := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp)] with z ha hb
    exact fderiv_fun_add (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))
  have hd := (hu.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have hd' := (hv.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  unfold complexHess
  rw [he.fderiv_eq,fderiv_fun_add hd hd']
  simp [levi,plus]
  <;> split_ands <;> ring

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)

variable {s : Set Plane}

include hv dk hd ha H in
theorem variation (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (a : LiftDomain v z s) (w : Z) (hD : y w ∈ a.D)
    (hw : liftPoint a.T a.q₀ w ∈ interior (body v z)) (u : A.TwoSpace α) :
    actual (coord (R a F k)) (jetValue u ∘ liftPoint a.T a.q₀) w =
      complexHess (fun z => jetValue u (U.q ((linearPart a.T)ᵀ *ᵥ tau z))) (coord (R a F k) w) := by
  let f := coord (R a F k)
  obtain ⟨g,hg⟩ := inverse_exists (genuine hv dk hd U hU a hD)
  rw [actual_eq hg ((H.interior_c2 hv u ha hw).comp w ((lift_smooth a.T a.q₀).contDiffAt.of_le (by simp)))]
  apply complexHess_congr
  have ht : Tendsto g (𝓝 (f w)) (𝓝 w) := by
    have hm := hg.smooth.continuousAt.tendsto
    rw [hg.left.self_of_nhds] at hm
    exact hm
  filter_upwards [ht.eventually ((isOpen_interior.preimage
      (lift_smooth a.T a.q₀).continuous).eventually_mem hw),hg.right] with t ht he
  have hm : U.g (liftPoint a.T a.q₀ (g t)) = (linearPart a.T)ᵀ *ᵥ tau t := by
    rw [hU]
    exact (dual_relation hv a k _ ht).1.trans (congrArg (fun w => (linearPart a.T)ᵀ *ᵥ tau w) he)
  exact congrArg (jetValue u) ((U.left _ ht).symm.trans (congrArg U.q hm))

#print axioms variation
#print axioms complex_add
end Expo
end PolarVolumes.LocalLift
