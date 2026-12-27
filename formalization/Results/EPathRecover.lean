import Results.ELogPath
import Results.EFluxRatio
import Results.EPathValue
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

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

open Continuation

include T H ha in
theorem equation_iff (j : Route) (U : Barrier (body v z)) (b t c : ℝ)
    (he : onPath j (fun x => U.ψ x - b) φ₀ U.q p₀ t c)
    (D : A.TwoSpace α → A.ZeroSpace α)
    (n : A.TwoSpace α →L[ℝ] ℝ) (a g : A.ZeroSpace α)
    (h1 : ∀ w, a.val.val.1 w = 1)
    (hg : ∀ x, descend g (U.q x) = parameter j (fun y => U.ψ y - b) φ₀ p₀ x)
    (ε : ℝ) (u : A.TwoSpace α) (d : ℝ) (p' : Plane → Plane)
    (hp : ∀ x, 0 < jacobian p' x ∧
      descend (D u) (U.q x) = Real.log (jacobian p' x / jacobian U.q x)) :
    (pathResidual D (A.inclusion α) n a g (Continuation.slope j * t) (Continuation.slope j) (ε,u,d)).1 = 0 ↔
    onPath j (fun y => U.ψ y - b + jetValue u (U.q y)) φ₀ p' p₀ (t+ε) (c+d) := by
  have ht := residual_iff j T.reference (U.primal.shift b) he
    (p':=p') (fun x => (hp x).1) (fun x => jetValue u (U.q x)) ε d
  rw [ht]
  have hc (x : Plane) := residual_value H D n a g h1 (Continuation.slope j * t) (Continuation.slope j)
    ε u d (interior_subset (U.mem x))
  constructor
  · intro hF x
    have hx := hc x
    rw [(hp x).2,hg,hF] at hx
    rw [← hx]
    have hq := interior_subset (U.mem x)
    have hq := (Set.Subset.refl (body v z) |>.trans (le_of_eq H.2.symm)) hq
    obtain ⟨w,hw⟩ := hq
    rw [← hw,descend_site]
    rfl
  · intro hF
    apply zero_of_primal T H ha U.primal
    intro x
    rw [hc,(hp x).2,hg]
    exact hF x

include hv dk hd T H ha in
theorem nearby_primal (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (j : Route) (b t c : ℝ)
    (he : onPath j (fun x => U.ψ x - b) φ₀ U.q p₀ t c)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α)) (hq : GeometricPolynomial v F z k L Q)
    (n : A.TwoSpace α →L[ℝ] ℝ) (a g : A.ZeroSpace α)
    (h1 : ∀ w, a.val.val.1 w = 1)
    (hg : ∀ x, descend g (U.q x) = parameter j (fun y => U.ψ y - b) φ₀ p₀ x) :
    ∀ᶠ u in 𝓝 (0:A.TwoSpace α),
      let f := fun x => U.ψ x - b + jetValue u (U.q x)
      let p := move (displacement v F z k u) ∘ U.q
      (∀ q ∈ body v z, 0 < 1 + descend (L u + Q u u) q) ∧ Primal (body v z) f p ∧
      ∀ ε d, let G := pathResidual (fluxLog L Q) (A.inclusion α) n a g (Continuation.slope j * t) (Continuation.slope j)
             (G (ε,u,d)).1 = 0 ↔ onPath j f φ₀ p p₀ (t+ε) (c+d) := by
  have hs := near_jacobian hv k dk hd H ha U L Q hq
  filter_upwards [hs, small_segments hs] with u hu he'
  intro f p
  refine ⟨hu.1,perturbed_primal hv k dk hd H ha U hU b u
    (fun s hs x => ((he' s hs).2 x).1),?_⟩
  intro ε d G
  exact equation_iff T H ha j U b t c he (fluxLog L Q) n a g h1 hg ε u d p hu.2

#print axioms equation_iff
#print axioms nearby_primal
end PolarVolumes.LocalLift
