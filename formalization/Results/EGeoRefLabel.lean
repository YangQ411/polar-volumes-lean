import Results.EGeoRefField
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

omit [Fintype ι] in
theorem extract_label (J : End2) (a : ι → Plane) (c : ι → ℝ) (l : List ι) (i : ι) (hi : i ∈ l) :
    let S := expand J a c l
    let T := expand J a c (l.erase i)
    S.den = c i * T.den ∧ S.num = c i • T.num + T.den • outer (a i) := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    by_cases e : j = i
    · subst j
      simp [expand]
    have h := ih (by simpa [Ne.symm e] using hi)
    dsimp only at h
    simp only [List.erase_cons_tail (by simpa using e : ¬(j == i) = true),
      expand,h.1,h.2,smul_add,smul_smul]
    refine ⟨by ring,?_⟩
    rw [mul_comm (c j) (c i),add_right_comm]

theorem kill_outer (A : End2) (a b : Plane) (c d : ℝ) :
    dot a ((entries (c • A + d • outer a)).adjugate *ᵥ b) =
      c * dot a ((entries A).adjugate *ᵥ b) := by
  simp [dot,Matrix.adjugate_fin_two,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    entries_apply,outer,cot_apply]
  ring

def faceMatrix (v : ι → Vec) (F : Fan ι) (z : Plane) (k : Plane → Plane) (i : ι)
    (q : Plane) : Mat :=
  (3 / Weight.disc v F z (fderiv ℝ k) q) •
   (entries (expand ((3:ℝ) • fderiv ℝ k q) (normal F z) (ℓ v z q)
     (Finset.univ.toList.erase i)).num).adjugate

def beta (v : ι → Vec) (F : Fan ι) (z : Plane) (k : Plane → Plane) (i : ι)
    (q h : Plane) := dot (normal F z i) (faceMatrix v F z k i q *ᵥ h)

theorem beta_eq (k : Plane → Plane) (i : ι) (q h : Plane) :
    dot (normal F z i) (invM v F z k q *ᵥ h) = ℓ v z q i * beta v F z k i q h := by
  have he := (extract_label ((3:ℝ) • fderiv ℝ k q) (normal F z) (ℓ v z q)
    Finset.univ.toList i (by simp)).2
  unfold invM beta faceMatrix Weight.num
  rw [he,Matrix.smul_mulVec,Matrix.smul_mulVec]
  rw [←cot_apply,map_smul,smul_eq_mul,cot_apply]
  conv_rhs => rw [←cot_apply,map_smul,smul_eq_mul,cot_apply]
  rw [kill_outer]
  ring

theorem label_shift (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (k : Plane → Plane) (i : ι) (q h : Plane) :
    ℓ v z (q + invM v F z k q *ᵥ h) i = ℓ v z q i * (1 + beta v F z k i q h) := by
  rw [affine v F z hv,← cot_apply,map_add,cot_apply,cot_apply,beta_eq]
  rw [affine v F z hv]
  ring

#print axioms label_shift
end FluxJet
end PolarVolumes.LocalLift
