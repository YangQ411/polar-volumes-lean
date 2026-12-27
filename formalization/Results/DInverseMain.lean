import Results.DInverseApply
import Results.DInverseStage
import Results.DBoundScalar
import Results.DGeoOperator
import Results.DGeoConstant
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

include hz hl in
/-- The geometric inverse on the original fixed compatible spaces.
The weak inverse, its metric factor and the geometric operator are outputs. -/
theorem geometric_augmented_equiv [Nonempty ι] (b r : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    Normalized f φ₀ p₀ → InverseStage f φ₀ U.q p₀ r →
    ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
      (m : space T.target.compact W hw →L[ℝ] ℝ)
      (R : Model.L (body v z) ℝ × ℝ →L[ℝ] space T.target.compact W hw × ℝ)
      (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
      (n : A.TwoSpace α →L[ℝ] ℝ) (a : A.TwoSpace α)
      (X : A.TwoSpace α → space T.target.compact W hw)
      (B : (A.TwoSpace α × ℝ) ≃L[ℝ] (A.ZeroSpace α × ℝ)) (C : ℝ),
      let j := J T.target.compact W hw
      let e := unitTest T.target.compact W hw
      let q := H.load T.target.compact ha
      0 < C ∧
      (∀ y ∈ interior (body v z), ∀ ξ,
        ‖W y ξ‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) ξ) ∧
      (∀ u : tests, m (test (Model.A T.target.compact) (derivL W T.target.compact hw) u) =
        ∫ x, u.val (U.q x) ∂jacMeasure p₀) ∧
      m e = volume.real (body v z) ∧
      (∀ g b' x, x = R (g,b') ↔ m x.1 = b' ∧ ∀ y,
        -energy j x.1 y + r * ⟪j x.1,j y⟫ - x.2 * ⟪j e,j y⟫ = ⟪g,j y⟫) ∧
      GeometricOperator v F z k α L ∧
      (∀ u, n u = ∫ x, jetValue u (U.q x) ∂jacMeasure p₀) ∧
      (∀ u, ‖n u‖ ≤ volume.real (body v z) * ‖A.inclusion α u‖) ∧
      (∀ x, (A.inclusion α a).val.val.1 x = 1) ∧ n a = volume.real (body v z) ∧
      n a ≠ 0 ∧ L a = 0 ∧
      (∀ u, ⇑(j (X u)) =ᵐ[volume.restrict (body v z)] jetValue u) ∧
      (∀ u, n u = m (X u)) ∧ (∀ u y, ⟪q (L u),j y⟫ = -energy j (X u) y) ∧
      (∀ u d, B (u,d) = (L u + r • A.inclusion α u - d • A.inclusion α a,n u)) ∧
      ∀ g b', let v' := B.symm (g,b')
              let w := R (q g,b')
              (X v'.1,v'.2) = w ∧ (j (X v'.1),v'.2) = (j w.1,w.2) ∧
              ‖v'.1‖ + |v'.2| ≤ C * (‖g‖ + |b'|) ∧
              (r = 0 → v'.2 = -(∫ y in body v z, descend g y) / volume.real (body v z)) := by
  intro U f hn hs
  obtain ⟨W,hw,m,R,hf,hm,hvol,hR,hzero⟩ :=
    stage_solver height hv hz T h k dh dk hd b r hn hs
  obtain ⟨L,hL⟩ := geometric_operator height hv h k dh dk hd T.target.compact H ha hl
  obtain ⟨n,a,X,h1,hmean,hbound,hea,hne,hX,hrep⟩ :=
    realize_operator height hv T h k dh dk hd H ha W hw hf m hm (U.primal.shift b) L hL
  obtain ⟨B,C,hC,he,hinv⟩ :=
    apply_upgrade height hv T h k dh dk hd H ha hl W hw hf m R r hR L a n X hrep
  refine ⟨W,hw,m,R,L,n,a,X,B,C,hC,hf,hm,hvol,hR,hL,hmean,hbound,h1,hea,hne,
    hL.constant H a h1,hX,hrep.mean,hrep.weak,he,?_⟩
  intro g b' v' w
  obtain ⟨heq,hb⟩ := hinv g b'
  have h2 : v'.2 = w.2 := congrArg Prod.snd heq
  refine ⟨heq,?_,hb,?_⟩
  · exact Prod.ext (congrArg (J T.target.compact W hw) (congrArg Prod.fst heq))
      h2
  intro hr
  exact h2.trans ((hzero hr _ b').trans (H.scalar_eq T.target.compact ha W hw g))

#print axioms geometric_augmented_equiv
end PolarVolumes.LocalLift
