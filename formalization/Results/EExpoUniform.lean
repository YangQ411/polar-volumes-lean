import Results.EExpoBlock
import Results.EExpoPositive
import Results.EExpoLevi
import Results.OpenLog
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

open OpenPath
variable (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (height : ∀ i, (v i).2.2 = 1) (hk : IsCompact (body v z)) (b : ℝ)

include hv dh dk hd height hk in
theorem frame_bounds [Finite I] (H : Genuine v z A)
    (S : I → Set Plane) (hs : ∀ i, IsOpen (S i)) (a : ∀ i, LiftDomain v z (S i))
    (hu : ∀ i, A.U i = domain (a i).T (a i).q₀ (S i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i w, w ∈ closure (A.U i) →
      δ ≤ (basic (a i) F h k b w).a ∧ δ ≤ determinant (basic (a i) F h k b w) := by
  let U := Weight.asBarrier v F z h k hv dh dk hd height hk
  let B (i : I) := basic (a i) F h k b
  have hb (i : I) (w : Z) (hw : w ∈ closure (A.U i)) : SmoothBlock (B i) w := by
    rw [hu] at hw
    exact basic_smooth hv h k dh dk hd b _ _ ((a i).valid hw) U rfl
  have hg (i : I) (w : Z) (hw : w ∈ closure (A.U i)) : Good (B i w) := by
    rw [hu] at hw
    exact (basic_closed hv h k dh dk hd height hk b (a i) (hs i) w hw).2
  have e := uniform_lower H (fun i w => (B i w).a)
    (fun i w hw => (hb i w hw).1.continuousAt.continuousWithinAt) (fun i w hw => (hg i w hw).1)
  have d := uniform_lower H (fun i w => determinant (B i w))
    (fun i w hw => (hb i w hw).det.continuousAt.continuousWithinAt) (fun i w hw => (hg i w hw).2)
  obtain ⟨δ,hδ,ha,hd⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and (e.and d)).exists
  exact ⟨δ,hδ,fun i w hw => ⟨ha i w hw,hd i w hw⟩⟩

include hv dh dk hd height hk in
theorem frame_fields [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (S : I → Set Plane) (hs : ∀ i, IsOpen (S i)) (a : ∀ i, LiftDomain v z (S i))
    (hu : ∀ i, A.U i = domain (a i).T (a i).q₀ (S i)) :
    ∃ (G : OpenPath.Block (X0 (A.weight α) id))
      (D : OpenPath.Block (A.TwoSpace α →L[ℝ] X0 (A.weight α) id)) (δ : ℝ),
      0 < δ ∧ (∀ x : A.Site, atSite G x = basic (a x.i) F h k b x.x) ∧
      (∀ x : A.Site, δ ≤ (atSite G x).a ∧ δ ≤ determinant (atSite G x)) ∧
      (∀ x : A.Site, ∃ g, InverseJet (coord (R (a x.i) F k)) x.x g) ∧
      ∀ (u : A.TwoSpace α) (x : A.Site) (g : Z → Z), InverseJet (coord (R (a x.i) F k)) x.x g →
        atInc D u x = complexHess ((jetValue u ∘ A.proj x.i) ∘ g) (coord (R (a x.i) F k) x.x) := by
  let U := Weight.asBarrier v F z h k hv dh dk hd height hk
  have reg (i : I) (w : Z) (hw : w ∈ closure (A.U i)) : Regular (coord (R (a i) F k)) w := by
    rw [hu] at hw
    exact genuine hv dk hd U rfl (a i) ((a i).valid hw)
  obtain ⟨D,hD⟩ := levi_field H ha hl _ reg
  obtain ⟨G,hG⟩ := block_field H ha hl (fun i => basic (a i) F h k b)
    (fun i w hw => basic_smooth hv h k dh dk hd b _ _ ((a i).valid (show w ∈ closure (domain (a i).T (a i).q₀ (S i)) by rwa [← hu])) U rfl)
  obtain ⟨δ,hδ,hr⟩ := frame_bounds hv h k dh dk hd height hk b H S hs a hu
  refine ⟨G,D,δ,hδ,hG,?_,fun x => inverse_exists (reg x.i x.x (subset_closure x.hx)),hD⟩
  intro x
  rw [hG]
  exact hr _ _ (subset_closure x.hx)

#print axioms frame_bounds
#print axioms frame_fields
end Expo
end PolarVolumes.LocalLift
