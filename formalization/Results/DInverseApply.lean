import Results.DInverseRealize
import Results.DBoundInverse
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel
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

include height hv dh dk hd hl in
theorem apply_upgrade
    (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ y ∈ interior (body v z), ∀ ξ,
      ‖W y ξ‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) ξ)
    (m : space T.target.compact W hw →L[ℝ] ℝ)
    (R : Model.L (body v z) ℝ × ℝ →L[ℝ] space T.target.compact W hw × ℝ)
    (r : ℝ) (hR : Inverse.WeakSolver (J T.target.compact W hw)
      (unitTest T.target.compact W hw) m r R)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α) (a : A.TwoSpace α)
    (n : A.TwoSpace α →L[ℝ] ℝ) (X : A.TwoSpace α → space T.target.compact W hw)
    (hx : Inverse.Realizes (J T.target.compact W hw) (unitTest T.target.compact W hw)
      m (H.loadCLM T.target.compact ha) (A.inclusion α) L (A.inclusion α a) n X) :
    ∃ (B : (A.TwoSpace α × ℝ) ≃L[ℝ] (A.ZeroSpace α × ℝ)) (C : ℝ), 0 < C ∧
      (∀ u d, B (u,d) = (L u + r • A.inclusion α u - d • A.inclusion α a,n u)) ∧
      ∀ g b, let v := B.symm (g,b)
             (X v.1,v.2) = R (H.load T.target.compact ha g,b) ∧
                ‖v.1‖ + |v.2| ≤ C * (‖g‖ + |b|) := by
  let j := J T.target.compact W hw
  let e := unitTest T.target.compact W hw
  let q := H.loadCLM T.target.compact ha
  let i := A.inclusion α
  obtain ⟨C,hC,hup⟩ := lifted_holder_upgrade height hv h k dh dk hd T.target.compact H ha hl W hw hf r
  have hc (x : space T.target.compact W hw) (g : A.ZeroSpace α) (d : ℝ)
      (he : Inverse.Equation j e r x (q g) d) :
      ∃ u, q (i u) = j x ∧ ‖u‖ ≤ C * (‖j x‖ + ‖g‖ + |d|) := by
    obtain ⟨u,heq,hb,_⟩ := hup x g d he
    exact ⟨u,Lp.ext ((H.load_eq T.target.compact ha (i u)).trans heq),hb⟩
  have hi : Function.Injective i := by
    intro u v huv
    apply H.jet_faithful T.target ha
    exact EventuallyEq.of_eq (congrArg descend huv)
  obtain ⟨B,hB,hv'⟩ := hx.equivalence (Inverse.dense_mass T.target.compact W hw)
    (H.load_injective T.target ha) hi hR hc
  obtain ⟨D,hD,hb⟩ := H.inverse_estimate T.target.compact ha W hw R hC
  refine ⟨B,D,hD,hB,?_⟩
  intro g b v
  obtain ⟨he,hh⟩ := hv' g b
  refine ⟨he,?_⟩
  have he' : v.2 = (R (H.load T.target.compact ha g,b)).2 := congrArg Prod.snd he
  rw [he']
  exact hb g b v.1 hh

#print axioms apply_upgrade
end PolarVolumes.LocalLift
