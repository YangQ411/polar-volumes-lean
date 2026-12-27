import Results.EExpoUniform
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

open OpenPath

theorem stable {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace W] [DiscreteTopology W] {w : W → W → ℝ}
    (G : OpenPath.Block (X0 w id)) (D : OpenPath.Block (X →L[ℝ] X0 w id))
    {δ : ℝ} (hp : 0 < δ)
    (h : ∀ x : W, δ ≤ (atSite G x).a ∧ δ ≤ determinant (atSite G x)) :
    ∀ᶠ u in 𝓝 (0:X), ∀ x : W, let B := plus (atSite G x) (atInc D u x); δ/2 ≤ B.a ∧ δ/2 ≤ determinant B ∧ Positive B := by
  obtain ⟨T,Q,hT⟩ := normalized_terms G D hp (fun x => (h x).2)
  have he : 0 < δ / 2 := by positivity
  filter_upwards [near_zero (Y:=X0 w id) T Q D.a he] with u hu
  intro x B
  have ha : δ/2 ≤ B.a := by
    have ht := (abs_lt.mp ((val_le (D.a u) x).trans_lt hu.2)).1
    change δ/2 ≤ (atSite G x).a + val (D.a u) x
    linarith [(h x).1]
  have hd : δ/2 ≤ determinant B := by
    have ht := (abs_lt.mp ((val_le (T u + Q u u) x).trans_lt hu.1)).1
    have hs : 1/2 ≤ determinant B / determinant (atSite G x) := by
      rw [show determinant B / determinant (atSite G x) = _ from (hT u x).2.2.symm]
      linarith
    have ht' := (le_div_iff₀ (hp.trans_le (h x).2)).mp hs
    linarith [(h x).2]
  exact ⟨ha,hd,positive B (he.trans_le ha) (he.trans_le hd)⟩

variable (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (height : ∀ i, (v i).2.2 = 1) (hk : IsCompact (body v z)) (b : ℝ)

include hv dh dk hd height hk in
theorem frame_stable [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (S : I → Set Plane) (hs : ∀ i, IsOpen (S i)) (a : ∀ i, LiftDomain v z (S i))
    (hu : ∀ i, A.U i = domain (a i).T (a i).q₀ (S i))
    (hp : ∀ i, A.proj i = liftPoint (a i).T (a i).q₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ u in 𝓝 (0:A.TwoSpace α), ∀ (i : I) w, w ∈ A.U i →
      ∀ g : Z → Z, InverseJet (coord (R (a i) F k)) w g →
      let B := plus (basic (a i) F h k b w)
        (complexHess ((jetValue u ∘ liftPoint (a i).T (a i).q₀) ∘ g) (coord (R (a i) F k) w))
      δ/2 ≤ B.a ∧ δ/2 ≤ determinant B ∧ Positive B := by
  obtain ⟨G,D,δ,hδ,hG,hB,_,hD⟩ := frame_fields hv h k dh dk hd height hk b H ha hl S hs a hu
  refine ⟨δ,hδ,?_⟩
  filter_upwards [stable (X:=A.TwoSpace α) (w:=A.weight α) G D hδ hB] with u hU
  intro i w hw g hg
  let x : A.Site := ⟨i,w,hw⟩
  have ht := hU x
  rw [hG,hD u x g hg] at ht
  rw [← hp]
  exact ht

#print axioms frame_stable
end Expo
end PolarVolumes.LocalLift
