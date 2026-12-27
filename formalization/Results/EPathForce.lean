import Results.EGeoRefMain
import Results.EPathStage
import Results.DInverseMain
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

open Continuation FluxJet

def EntropyReference (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : Target (body v z)) (f₀ : Plane → ℝ) (p₀ : Plane → Plane) : Prop :=
  ∃ (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (b : ℝ),
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height T.compact
    f₀ = (fun x => U.ψ x - b) ∧ p₀ = U.q

theorem EntropyReference.smooth (hr : EntropyReference height hv T.target φ₀ p₀) :
    ContDiff ℝ ∞ φ₀ := by
  obtain ⟨dh,dk,hd,b,hf,hp⟩ := hr
  exact TraceRef.smooth_primal (Weight.asBarrier v F z _ _ hv dh dk hd height T.target.compact)
    (hp ▸ T.reference : Primal (body v z) φ₀ _)

include H ha hl in
theorem forcing (hr : EntropyReference height hv T.target φ₀ p₀)
    (j : Route) (b t c : ℝ) (ht : t ∈ allowed j) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    onPath j f φ₀ U.q p₀ t c →
    ∃ g : A.ZeroSpace α, ChartSmooth g ∧ ∀ x, descend g (U.q x) = parameter j f φ₀ p₀ x := by
  intro U f he
  cases j with
  | second =>
    exact second_smooth height hv h k dh dk hd T.target.compact H ha hl b
      T.reference (t:=t) (c:=c) (ne_of_lt (show t ∈ Ico (0:ℝ) 1 from ht).2) he
  | first =>
    obtain ⟨dh₀,dk₀,hd₀,b₀,hf,hp⟩ := hr
    obtain ⟨R,hs,hR⟩ := first_barrier height hv T.target dh₀ dk₀ hd₀ b₀ k dk H ha hl
    refine ⟨(-1:ℝ) • R,?_,?_⟩
    · intro i x hx
      have hm : (descend ((-1:ℝ) • R) ∘ A.proj i) =
          fun y => (-1:ℝ) * (descend R ∘ A.proj i) y := by
        funext y
        exact descend_smul _ _ _
      rw [hm]
      exact contDiffAt_const.mul (hs i x hx)
    intro x
    rw [descend_smul,hR _ (U.mem x),neg_one_mul,parameter]
    have hh : Reference.g v F z (U.q x) + k (U.q x) = x := U.right x
    rw [hh]
    exact congrArg Neg.neg (congrArg₂ (fun f p => ricci f p x) hf.symm hp.symm)

#print axioms EntropyReference.smooth
#print axioms forcing
end PolarVolumes.LocalLift
