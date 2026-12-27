import Results.GPathGlobal
import Results.GLimitJoint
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

open PathCompact Schauder



/-- The same subsequence controls all fixed lifted charts and the true
primal gradients. The scalar is retained through reconstruction. -/
theorem positive_joint_limit_II (H : Genuine v z A) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun y => U.ψ y - b
    ∀ T : PathData (body v z) φ₀ U.q, PositiveEstimates height hv T →
    ∀ (f : ℕ → Plane → ℝ) (p : ℕ → Plane → Plane) (t c : ℕ → ℝ) (t₀ : ℝ),
      t₀ ∈ Ioc (0:ℝ) 1 → Tendsto t atTop (𝓝 t₀) →
      (∀ n, t n ∈ Ico (0:ℝ) 1) →
      (∀ n, Primal (body v z) (f n) (p n) ∧ Normalized (f n) φ₀ U.q ∧
        Equation (f n) φ₀ (p n) U.q (t n) (c n) ∧ Reconstructed height hv T.target (f n) (p n)) →
      ∃ N : ℕ, ∃ w : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (w n) ∧ ∀ x, w n (U.q x) = f (n+N) x - φ₀ x) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (c₀ : ℝ) (W : Plane → ℝ),
        Tendsto (fun n => t (σ n + N)) atTop (𝓝 t₀) ∧ Tendsto (fun n => c (σ n + N)) atTop (𝓝 c₀) ∧ ContinuousOn W (body v z) ∧
        (∀ q ∈ body v z, Tendsto (fun n => w (σ n) q) atTop (𝓝 (W q))) ∧
        let u := fun x => φ₀ x + W (U.q x)
        let q := baseGrad u
        Primal (body v z) u q ∧ Normalized u φ₀ U.q ∧
        Equation u φ₀ q U.q t₀ c₀ ∧ Reconstructed height hv T.target u q ∧
        (∀ x, Tendsto (fun n => f (σ n + N) x) atTop (𝓝 (u x)) ∧
          Tendsto (fun n => p (σ n + N) x) atTop (𝓝 (q x)) ∧
          Tendsto (fun n => jacobian (p (σ n + N)) x) atTop (𝓝 (jacobian q x)) ∧
          Tendsto (fun n => Real.log (jacobian (p (σ n + N)) x / jacobian U.q x)) atTop
            (𝓝 (Real.log (jacobian q x / jacobian U.q x)))) ∧
        ∀ {s : Set Plane} (a : LiftDomain v z s), IsOpen s →
          ∀ x ∈ domain a.T a.q₀ s, ContDiffAt ℝ ∞ (pull a W) x ∧
          ∃ g, InverseJet (coordinate a F) x g ∧
            determinant (complexHess ((refPot a F b + pull a W) ∘ g) (coordinate a F x)) =
              determinant (complexHess (refPot a F b ∘ g) (coordinate a F x)) *
                Real.exp (refRicci a F b x - 3*t₀*pull a W x + c₀) ∧
            ∀ᶠ y in 𝓝 (coordinate a F x),
              Tendsto (fun n => chartEntries ((refPot a F b + pull a (w (σ n))) ∘ g) y) atTop
                (𝓝 (chartEntries ((refPot a F b + pull a W) ∘ g) y)) := by
  intro U φ₀ T hm f p t c t₀ hs ht₀ ht h
  obtain ⟨δ,hδ,N,hN,hb⟩ := positive_tail hs ht₀ ht
  refine ⟨N,?_⟩
  exact joint_limit_II height hv dh dk hd hk b H T hδ.1 (hm δ hδ)
    Calabi.path_II_uniform_lip (fun n => f (n+N)) (fun n => p (n+N))
    (fun n => t (n+N)) (fun n => c (n+N)) t₀ hN hb (fun n => h (n+N))

#print axioms positive_joint_limit_II
end Expo
end PolarVolumes.LocalLift
