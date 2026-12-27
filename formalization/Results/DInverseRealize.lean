import Results.DInverseEquiv
import Results.DEnergyWeak
import Results.DBoundLoad
import Results.RealizeMean
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000
namespace Inverse
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

@[instance_reducible] def subgroup (S : Submodule ℝ (X × Y × Z)) :
    NormedAddCommGroup S := inferInstance

@[instance_reducible] def subspace (S : Submodule ℝ (X × Y × Z)) :
    NormedSpace ℝ S := inferInstance

variable {J E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance jetGroup (B : Cover J E Q) (β : ℝ) : NormedAddCommGroup (B.TwoSpace β) :=
  subgroup (X:=B.ZeroSpace β) (Y:=Field (B.weight β) (Grad E)) (Z:=Field (B.weight β) (Hess E))
    (jets (B.weight β) B.point B.U B.coord)

instance jetSpace (B : Cover J E Q) (β : ℝ) : NormedSpace ℝ (B.TwoSpace β) :=
  subspace (X:=B.ZeroSpace β) (Y:=Field (B.weight β) (Grad E)) (Z:=Field (B.weight β) (Hess E))
    (jets (B.weight β) B.point B.U B.coord)

end Inverse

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

variable {φ : Plane → ℝ} {p : Plane → Plane}

include height hv dh dk hd in
theorem realize_operator
    (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ y ∈ interior (body v z), ∀ ξ,
      ‖W y ξ‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) ξ)
    (m : space T.target.compact W hw →L[ℝ] ℝ)
    (hm : ∀ a : tests, m (test (Model.A T.target.compact) (derivL W T.target.compact hw) a) =
      ∫ x, a.val (p x) ∂jacMeasure p₀)
    (pr : Primal (body v z) φ p)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (hL : GeometricOperator v F z k α L) :
    let j := J T.target.compact W hw
    let e := unitTest T.target.compact W hw
    ∃ (n : A.TwoSpace α →L[ℝ] ℝ) (a : A.TwoSpace α)
        (X : A.TwoSpace α → space T.target.compact W hw),
      (∀ x, (A.inclusion α a).val.val.1 x = 1) ∧
      (∀ u, n u = ∫ x, jetValue u (p x) ∂jacMeasure p₀) ∧
      (∀ u, ‖n u‖ ≤ volume.real (body v z) * ‖A.inclusion α u‖) ∧
      n a = volume.real (body v z) ∧ n a ≠ 0 ∧
      (∀ u, ⇑(j (X u)) =ᵐ[volume.restrict (body v z)] jetValue u) ∧
      Inverse.Realizes j e m (H.loadCLM T.target.compact ha) (A.inclusion α) L
        (A.inclusion α a) n X := by
  intro j e
  obtain ⟨n,a,hb,_,hea,hne,h1,hn⟩ := H.normalized_mean ha T.target pr T.reference
  choose X hX _ hmean using fun u : A.TwoSpace α =>
    H.energy_with_mean hv T.target pr T.reference m hm u ha
  refine ⟨n,a,X,h1,hn,hb,hea,hne,hX,H.load_one T.target.compact ha W hw _ h1,?_,?_,?_⟩
  · intro u
    apply Lp.ext
    exact (H.load_eq T.target.compact ha (A.inclusion α u)).trans (hX u).symm
  · intro u
    exact (hn u).trans (hmean u).symm
  · intro u
    exact H.operator_weak height hv h k dh dk hd T.target.compact ha W hw hf L hL u (X u) (hX u)

#print axioms realize_operator
end PolarVolumes.LocalLift
