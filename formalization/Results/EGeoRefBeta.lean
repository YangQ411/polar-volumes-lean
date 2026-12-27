import Results.EGeoRefLabel
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

open Transverse.Label

theorem face_smooth {k : Plane → Plane} {q : Plane}
    (dk : ContDiffAt ℝ ∞ k q)
    (hd : 0 < Weight.disc v F z (fderiv ℝ k) q)
    (i : ι) (r c : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => faceMatrix v F z k i y r c) q := by
  have hJ : ContDiffAt ℝ ∞ (fun x => (3:ℝ) • fderiv ℝ k x) q :=
    (contDiffAt_const (c:=(3:ℝ))).smul (dk.fderiv_right (by simp))
  obtain ⟨_,hn,_⟩ := rec_smooth _ (normal F z) (ℓ v z) hJ
    (fun j => (smooth ⟨_,label_poly v z j⟩).contDiffAt) (Finset.univ.toList.erase i)
  have hs := (contDiffAt_const (c:=(3:ℝ))).div (inv_smooth v F z k dk hd).1 hd.ne'
  fin_cases r <;> fin_cases c <;> simp [faceMatrix,Matrix.adjugate_fin_two] <;>
    first | exact hs.mul (entry_smooth hn _ _) | exact (hs.mul (entry_smooth hn _ _)).neg

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem smooth_action (M : Plane → Mat) {q h : X → Plane} {x : X}
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun y => M y i j) (q x))
    (hq : ContDiffAt ℝ ∞ q x) (hh : ContDiffAt ℝ ∞ h x) :
    ContDiffAt ℝ ∞ (fun z => M (q z) *ᵥ h z) x := by
  apply contDiffAt_pi.mpr
  intro i
  change ContDiffAt ℝ ∞ (fun z => ∑ j, M (q z) i j * h z j) x
  exact ContDiffAt.sum fun j _ => ((hs i j).comp x hq).mul ((contDiffAt_pi.mp hh) j)

theorem beta_smooth {k : Plane → Plane} {q h : X → Plane} {x : X}
    (dk : ContDiffAt ℝ ∞ k (q x))
    (hd : 0 < Weight.disc v F z (fderiv ℝ k) (q x))
    (i : ι) (hq : ContDiffAt ℝ ∞ q x) (hh : ContDiffAt ℝ ∞ h x) :
    ContDiffAt ℝ ∞ (fun w => beta v F z k i (q w) (h w)) x :=
  (cot (normal F z i)).contDiff.contDiffAt.comp x (smooth_action (faceMatrix v F z k i) (face_smooth dk hd i) hq hh)

theorem label_factor (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (k : Plane → Plane) (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (h : Plane → Plane) (dh : ∀ y ∈ body v z, ContDiffAt ℝ ∞ h y) (i : ι) :
    ∃ R : Plane → ℝ, ∀ y ∈ body v z, ContDiffAt ℝ ∞ R y ∧
      ℓ v z (y + invM v F z k y *ᵥ h y) i = ℓ v z y i * R y := by
  refine ⟨fun y => 1 + beta v F z k i y (h y),fun y hy => ⟨?_,label_shift hv k i y (h y)⟩⟩
  exact contDiffAt_const.add (beta_smooth (q:=id) (dk _ hy) (hd _ hy) i contDiffAt_id (dh _ hy))

#print axioms label_factor
end FluxJet
end PolarVolumes.LocalLift
