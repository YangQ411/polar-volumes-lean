import Results.CAtlasGlobal
import Results.CTestPath
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 360000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z)) (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)

include height hv dh dk hd hl in
/-- Full lifted regularity for every weak graph solution, on the given finite
cover. The quantitative constant precedes the solution and all forcing data. -/
theorem lifted_holder_upgrade
    (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ y ∈ interior (body v z), ∀ ξ,
      ‖W y ξ‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) ξ) (r : ℝ) :
    let j := J hk W hw
    let e := unitTest hk W hw
    ∃ C : ℝ, 0 < C ∧ ∀ (X : space hk W hw) (g : A.ZeroSpace α) (d : ℝ),
      (∀ Y, -energy j X Y + r * ⟪j X,j Y⟫ - d * ⟪j e,j Y⟫ = ⟪H.load hk ha g,j Y⟫) →
      ∃ u : A.TwoSpace α,
        (jetValue u =ᵐ[volume.restrict (body v z)] ⇑(j X)) ∧
        ‖u‖ ≤ C * (‖j X‖ + ‖g‖ + |d|) ∧
        ∀ i, ContDiffOn ℝ 2 (jetValue u ∘ A.proj i) (A.U i) := by
  intro j e
  let U := Weight.asBarrier v F z h k hv dh dk hd height hk
  obtain ⟨C,hC,he⟩ := H.from_lifts hv dk hd U rfl hk ha hl r
  exact ⟨C,hC,fun X g d eq => he _ g d
    (labelled_weak_lift height hv h k dh dk hd hk W hw hf r X (H.load hk ha g) d eq)⟩

include height hv dh dk hd hl in
theorem actual_holder_upgrade [Nonempty ι] :
    ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W),
      (∀ y ∈ interior (body v z), ∀ ξ,
        ‖W y ξ‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) ξ) ∧
      ∀ r : ℝ,
        let j := J hk W hw
        let e := unitTest hk W hw
        ∃ C : ℝ, 0 < C ∧ ∀ (X : space hk W hw) (g : A.ZeroSpace α) (d : ℝ),
          (∀ Y, -energy j X Y + r * ⟪j X,j Y⟫ - d * ⟪j e,j Y⟫ = ⟪H.load hk ha g,j Y⟫) →
          ∃ u : A.TwoSpace α,
            (jetValue u =ᵐ[volume.restrict (body v z)] ⇑(j X)) ∧
            ‖u‖ ≤ C * (‖j X‖ + ‖g‖ + |d|) ∧
            ∀ i, ContDiffOn ℝ 2 (jetValue u ∘ A.proj i) (A.U i) := by
  have hs (y) (hy : y ∈ body v z) : ContinuousAt (fderiv ℝ k) y :=
    (dk y hy).continuousAt_fderiv (by simp)
  have he := Weight.axes v F z h k hv dh dk hd height hk
  obtain ⟨W,hw,hf⟩ := labelled_weight hv (fderiv ℝ k) hs hd he
  exact ⟨W,hw,hf,lifted_holder_upgrade height hv h k dh dk hd hk H ha hl W hw hf⟩

#check @lifted_holder_upgrade
#print axioms lifted_holder_upgrade
#print axioms actual_holder_upgrade
end PolarVolumes.LocalLift
