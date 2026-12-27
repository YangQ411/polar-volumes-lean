import Results.EPathCore
import Results.EGeoMain
import Results.EFluxRatio
import Results.EPathStage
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

def inverseData (v : ι → Vec) (F : Fan ι) (z : Plane) (k p p₀ : Plane → Plane) (r : ℝ)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (n : A.TwoSpace α →L[ℝ] ℝ) (a : A.TwoSpace α)
    (B : (A.TwoSpace α × ℝ) ≃L[ℝ] (A.ZeroSpace α × ℝ)) (C : ℝ) : Prop :=
  0 < C ∧ GeometricOperator v F z k α L ∧ GeometricPolynomial v F z k L Q ∧
  (∀ u, n u = ∫ x, jetValue u (p x) ∂jacMeasure p₀) ∧
  (∀ w, (A.inclusion α a).val.val.1 w = 1) ∧
  (∀ u d, B (u,d) = (L u + r • A.inclusion α u - d • A.inclusion α a,n u)) ∧
  ∀ g b, let w := B.symm (g,b)
         ‖w.1‖ + |w.2| ≤ C * (‖g‖ + |b|) ∧
         (r = 0 → w.2 = -(∫ q in body v z, descend g q) / volume.real (body v z))

include hz H ha hl in
theorem inverse_data [Nonempty ι] (j : Route) (b t c : ℝ)
    (hr : ContDiff ℝ ∞ φ₀) (ht : t ∈ allowed j) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    Normalized f φ₀ p₀ → onPath j f φ₀ U.q p₀ t c →
    ∃ (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
      (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
      (n : A.TwoSpace α →L[ℝ] ℝ) (a : A.TwoSpace α)
      (B : (A.TwoSpace α × ℝ) ≃L[ℝ] (A.ZeroSpace α × ℝ)) (C : ℝ),
      inverseData v F z k U.q p₀ (Continuation.slope j * t) L Q n a B C := by
  intro U f hn he
  obtain ⟨W,hw,m,R,L,n,a,X,B,C,hC,_,_,_,_,hL,hm,_,h1,_,_,_,_,_,_,hB,hout⟩ :=
    geometric_augmented_equiv height hv hz T h k dh dk hd H ha hl b (Continuation.slope j*t) hn
      (inverse_stage j hr ht he)
  obtain ⟨Q,hQ⟩ := geometric_quadratic height hv h k dh dk hd T.target.compact H ha hl L hL
  exact ⟨L,Q,n,a,B,C,hC,hL,hQ,hm,h1,hB,fun g d => (hout g d).2.2⟩

#print axioms inverse_data
end PolarVolumes.LocalLift
