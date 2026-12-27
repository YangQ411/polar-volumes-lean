import Results.ERebuildMain
import Results.ERebuildMove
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


include H ha in
theorem reconstruct_jet (b : ℝ) (u : A.TwoSpace α)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (hq : GeometricPolynomial v F z k L Q)
    (hp : ∀ q ∈ body v z, 0 < 1 + descend (L u + Q u u) q)
    (hs : ∀ i, ContDiffOn ℝ ∞ (jetValue u ∘ A.proj i) (A.U i)) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b + jetValue u (U.q x)
    let p := move (displacement v F z k u) ∘ U.q
    Primal (body v z) f p →
      (∃ w, ContDiff ℝ ∞ w ∧ EqOn w (jetValue u) (body v z)) ∧
      Reconstructed height hv T.target f p := by
  intro U f p P
  obtain ⟨w,hw,he⟩ := H.smooth_extension hs
  obtain ⟨hy,R,hR⟩ := smooth_move hv k dk hd hw
  obtain ⟨he',hj⟩ := smooth_jacobian T k H ha u w he L Q hq hp hy
  let Y := move (baseFlux (invM v F z k) w)
  have hf : (fun x => U.ψ x - b + w (U.q x)) = f := by
    funext x
    rw [he (interior_subset (U.mem x))]
  have hg : Y ∘ U.q = p := funext fun x => he' (U.mem x)
  refine ⟨⟨w,hw,he⟩,?_⟩
  rw [← hf,← hg]
  apply rebuild height hv T.target h k dh dk hd b w hw Y hy hj R
    (fun i y h => (hR i y h).1) (fun i y h => (hR i y h).2)
  change Primal (body v z) (fun x => U.ψ x - b + w (U.q x)) (Y ∘ U.q)
  rw [hf,hg]
  exact P

#print axioms reconstruct_jet
end PolarVolumes.LocalLift
