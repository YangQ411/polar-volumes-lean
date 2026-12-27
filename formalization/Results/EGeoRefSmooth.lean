import Results.EGeoRefBase
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

open Transverse.Label
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem correction_smooth (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (q : X → Plane) (hq : ContDiff ℝ ∞ q) {x : X}
    (hx : ∀ᶠ y in 𝓝 x, q y ∈ body v z) : ContDiffAt ℝ ∞ (h ∘ q) x := by
  apply contDiffAt_infty.mpr
  intro n
  have hm : ContDiffAt ℝ ∞ (fun y => (cotL (k (q y))).comp (fderiv ℝ q y)) x :=
    (cotL.contDiff.contDiffAt.comp x ((dk _ hx.self_of_nhds).comp x hq.contDiffAt)).clm_comp
      (hq.fderiv_right (by simp)).contDiffAt
  have hw (m : ℕ) : ContDiffAt ℝ (m+1) (h ∘ q) x :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,⟨_,hx,fun y hy =>
      (dh _ hy).comp y (hq.differentiable (by simp) y).hasFDerivAt⟩,hm.of_le (by simp)⟩
  exact (hw n).of_le (by simp)

theorem cleared_smooth (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y) (b : ℝ)
    (q : X → Plane) (hq : ContDiff ℝ ∞ q) {x : X}
    (hx : ∀ᶠ y in 𝓝 x, q y ∈ body v z) :
    ContDiffAt ℝ ∞ (cleared v F z h k b ∘ q) x := by
  have he := hx.self_of_nhds
  have hu := correction_smooth h k dh dk q hq hx
  have hs := (inv_smooth v F z k (dk _ he) (hd _ he)).1
  have ha := (hs.log (hd _ he).ne').comp x hq.contDiffAt
  have hc : ContDiffAt ℝ ∞ (Reference.offset v z ∘ q) x := by
    apply ContDiffAt.comp _ _ hq.contDiffAt
    exact ContDiffAt.sum fun i _ => contDiffAt_const.mul (smooth ⟨_,label_poly v z i⟩).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun y => ∑ i, (ℓ v z (q y) i - 1)) x :=
    ContDiffAt.sum fun i _ => ((smooth ⟨_,label_poly v z i⟩).contDiffAt.comp x
      hq.contDiffAt).sub contDiffAt_const
  have hd₁ := (cot (Reference.offsetGrad F z)).contDiff.contDiffAt.comp x hq.contDiffAt
  have hd₂ := (cotL.contDiff.contDiffAt.comp x
    ((dk _ he).comp x hq.contDiffAt)).clm_apply hq.contDiffAt
  exact (ha.sub ((hd₁.sub hc).add hr)).sub (contDiffAt_const.mul
    ((hd₂.sub hu).sub contDiffAt_const))

#print axioms cleared_smooth
end FluxJet
end PolarVolumes.LocalLift
