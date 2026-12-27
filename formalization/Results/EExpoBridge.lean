import Results.EExpoBaseSmooth
import Results.EExpoActual
import Results.EExpoDual
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

theorem complexHess_congr {u v : Z → ℝ} {w : Z} (e : u =ᶠ[𝓝 w] v) :
    complexHess u w = complexHess v w := by
  rw [complexHess,complexHess,(e.fderiv (𝕜:=ℝ)).fderiv_eq]

def basic (a : LiftDomain v z s) (F : Fan ι) (h : Plane → ℝ) (k : Plane → Plane) (b : ℝ) :=
  actual (coord (R a F k)) (base a F h k b)

variable (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (height : ∀ i, (v i).2.2 = 1) (hk : IsCompact (body v z)) (b : ℝ)

include hv dh dk hd in
theorem basic_smooth (a : LiftDomain v z s) (w : Z) (hw : y w ∈ a.D)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k) :
    SmoothBlock (basic a F h k b) w := by
  exact actual_smooth (genuine hv dk hd U hU a hw) (base_smooth hv a h k dh dk b w hw)

include hv dh dk hd height hk in
theorem basic_interior (a : LiftDomain v z s) (w : Z) (hD : y w ∈ a.D)
    (hw : liftPoint a.T a.q₀ w ∈ interior (body v z)) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    basic a F h k b w =
      complexHess (fun z => let x := (linearPart a.T)ᵀ *ᵥ tau z; U.ψ x - b - dot x a.q₀) (coord (R a F k) w) := by
  intro U
  let f := coord (R a F k)
  obtain ⟨g,hg⟩ := inverse_exists (genuine hv dk hd U rfl a hD)
  rw [basic,actual_eq hg ((base_smooth hv a h k dh dk b w hD).of_le (by simp))]
  apply complexHess_congr
  have ht : Tendsto g (𝓝 (f w)) (𝓝 w) := by
    have hm := hg.smooth.continuousAt.tendsto
    rw [hg.left.self_of_nhds] at hm
    exact hm
  filter_upwards [ht.eventually ((isOpen_interior.preimage
      (lift_smooth a.T a.q₀).continuous).eventually_mem hw),hg.right] with u hu he
  have hm : U.g (liftPoint a.T a.q₀ (g u)) = (linearPart a.T)ᵀ *ᵥ tau u :=
    (dual_relation hv a k _ hu).1.trans (congrArg (fun w => (linearPart a.T)ᵀ *ᵥ tau w) he)
  exact (base_relation hv a h k dh dk hd height hk b _ hu).trans
    (congrArg (fun x => U.ψ x - b - dot x a.q₀) hm)

#print axioms basic_interior
end Expo
end PolarVolumes.LocalLift
