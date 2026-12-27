import RoundTwoPlus.Targets

/-! Affine change of center and polar body for ordinary covolume-one area. -/
noncomputable section
namespace Sharp
open PolarVolumes.Area RoundTwo IntermediateField MeasureTheory Set Matrix

namespace Cov

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def act (M : Mat) (b x : Plane) := M.toLin' x + b

def body (P : Set Plane) (z : Plane) : Set Plane := {y | ∀ x ∈ P, dot (x-z) y ≤ 1}

def minAt (P : Set Plane) (z : Plane) : Prop :=
  z ∈ interior P ∧ IsMinOn (Minimum.area P) (interior P) z

variable (M : Mat) (b : Plane) (P : Set Plane)

theorem pairing (x y : Plane) : dot (M.toLin' x) y = dot x (Mᵀ.toLin' y) := by
  simp only [dot, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.transpose_apply]
  ring

theorem polar_preimage (z : Plane) :
    body (act M b '' P) (act M b z) = Mᵀ.toLin' ⁻¹' body P z := by
  ext y
  simp only [body, act, mem_preimage, mem_ofPred_eq, forall_mem_image,
    add_sub_add_right_eq_sub, ← map_sub, pairing]

theorem polar_image (h : M.det ≠ 0) (z : Plane) :
    body (act M b '' P) (act M b z) = (Mᵀ)⁻¹.toLin' '' body P z := by
  have ht : IsUnit Mᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr h
  rw [polar_preimage]
  ext y
  constructor
  · intro hy
    refine ⟨Mᵀ.toLin' y, hy, ?_⟩
    rw [← Matrix.toLin'_mul_apply, nonsing_inv_mul _ ht, Matrix.toLin'_one, LinearMap.id_apply]
  · rintro ⟨v, hv, rfl⟩
    rw [mem_preimage, ← Matrix.toLin'_mul_apply, mul_nonsing_inv _ ht,
      Matrix.toLin'_one, LinearMap.id_apply]
    exact hv

theorem change_area (h : M.det ≠ 0) (z : Plane) :
    Minimum.area (act M b '' P) (act M b z) = Minimum.area P z / |M.det| := by
  have ht : LinearMap.det Mᵀ.toLin' ≠ 0 := by
    rw [LinearMap.det_toLin', det_transpose]
    exact h
  change (volume (body (act M b '' P) (act M b z))).toReal =
    (volume (body P z)).toReal / |M.det|
  rw [polar_preimage, Measure.addHaar_preimage_linearMap volume ht, LinearMap.det_toLin',
    det_transpose, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_inv, div_eq_mul_inv, mul_comm]

def home (h : M.det ≠ 0) : Plane ≃ₜ Plane :=
  let e := M.toLin'.equivOfDetNeZero (by rw [LinearMap.det_toLin']; exact h)
  e.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight b)

theorem hull (S : Set Plane) :
    act M b '' convexHull ℝ S = convexHull ℝ (act M b '' S) :=
  (M.toLin'.toAffineMap + AffineMap.const ℝ Plane b).image_convexHull S

theorem inside (h : M.det ≠ 0) : interior (act M b '' P) = act M b '' interior P :=
  ((home M b h).image_interior P).symm

theorem inside_iff (h : M.det ≠ 0) (z : Plane) :
    act M b z ∈ interior (act M b '' P) ↔ z ∈ interior P := by
  rw [inside M b P h]
  exact (home M b h).injective.mem_set_image

theorem change_min (h : M.det ≠ 0) (z : Plane) :
    IsMinOn (Minimum.area (act M b '' P)) (interior (act M b '' P)) (act M b z) ↔
    IsMinOn (Minimum.area P) (interior P) z := by
  rw [inside M b P h]
  have hp := abs_pos.mpr h
  constructor
  · intro hm x hx
    have e : Minimum.area (act M b '' P) (act M b z) ≤
        Minimum.area (act M b '' P) (act M b x) := hm (mem_image_of_mem (act M b) hx)
    rwa [change_area M b P h, change_area M b P h, div_le_div_iff_of_pos_right hp] at e
  · rintro hm _ ⟨x,hx,rfl⟩
    change Minimum.area (act M b '' P) (act M b z) ≤ Minimum.area (act M b '' P) (act M b x)
    rw [change_area M b P h, change_area M b P h, div_le_div_iff_of_pos_right hp]
    exact hm hx

theorem minAt_iff (h : M.det ≠ 0) (z : Plane) :
    minAt (act M b '' P) (act M b z) ↔ minAt P z :=
  and_congr (inside_iff M b P h z) (change_min M b P h z)

theorem change_unique (h : M.det ≠ 0) :
    (∃! z, minAt P z) ↔ ∃! w, minAt (act M b '' P) w := by
  apply (home M b h).toEquiv.existsUnique_congr
  exact fun z => (minAt_iff M b P h z).symm

theorem value (h : M.det ≠ 0) (z w : Plane) (hz : minAt P z)
    (hw : minAt (act M b '' P) w) :
    Minimum.area (act M b '' P) w = Minimum.area P z / |M.det| := by
  rw [← change_area M b P h z]
  have ht := (minAt_iff M b P h z).mpr hz
  exact le_antisymm (hw.2 ht.1) (ht.2 hw.1)

def sameField (v w : ℝ) : Prop :=
  ℚ⟮v⟯ = ℚ⟮w⟯ ∧
  Module.finrank ℚ ℚ⟮v⟯ = Module.finrank ℚ ℚ⟮w⟯ ∧
  (IsAlgebraic ℚ v ↔ IsAlgebraic ℚ w)

theorem rational_det (hr : ∀ i j, ∃ d : ℚ, (d : ℝ) = M i j) :
    ∃ d : ℚ, (d : ℝ) = M.det := by
  choose d hd using hr
  refine ⟨d 0 0 * d 1 1 - d 0 1 * d 1 0, ?_⟩
  rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, hd, hd, hd, hd, Matrix.det_fin_two]

theorem change_field (h : M.det ≠ 0) (hr : ∃ d : ℚ, (d : ℝ) = M.det) (z : Plane) :
    sameField (Minimum.area P z) (Minimum.area (act M b '' P) (act M b z)) := by
  obtain ⟨d, hd⟩ := hr
  have hn : d ≠ 0 := by
    intro he
    apply h
    rw [← hd, he, Rat.cast_zero]
  have hu : |d|⁻¹ ≠ 0 := inv_ne_zero (abs_ne_zero.mpr hn)
  have he : Minimum.area (act M b '' P) (act M b z) =
      algebraMap ℚ ℝ (|d|⁻¹) * Minimum.area P z := by
    rw [change_area M b P h, div_eq_mul_inv, mul_comm]
    simp [hd]
  rw [he]
  exact Transfer.rescale _ _ hu

theorem back (h : M.det ≠ 0) (hr : ∃ d : ℚ, (d : ℝ) = M.det)
    {w : Plane} (hw : w ∈ interior (act M b '' P))
    (hm : IsMinOn (Minimum.area (act M b '' P)) (interior (act M b '' P)) w) :
    ∃ z ∈ interior P, IsMinOn (Minimum.area P) (interior P) z ∧ act M b z = w ∧
      Minimum.area (act M b '' P) w = Minimum.area P z / |M.det| ∧
      sameField (Minimum.area P z) (Minimum.area (act M b '' P) w) := by
  rw [inside M b P h] at hw
  obtain ⟨z,hz,rfl⟩ := hw
  exact ⟨z,hz,(change_min M b P h z).mp hm,rfl,change_area M b P h z,
    change_field M b P h hr z⟩

end Cov

open Cov

/-- C1. Pointwise polar transport, covolume, correspondence of minima and their fields. -/
theorem C1 (M : Mat) (b : Plane) (P : Set Plane) (h : M.det ≠ 0) :
    let Q := act M b '' P
    (∀ z, body Q (act M b z) = (Mᵀ)⁻¹.toLin' '' body P z) ∧
    (∀ z, Minimum.area Q (act M b z) = Minimum.area P z / |M.det|) ∧
    interior Q = act M b '' interior P ∧
    (∀ z, minAt Q (act M b z) ↔ minAt P z) ∧
    ((∃! z, minAt P z) ↔ ∃! w, minAt Q w) ∧
    (∀ z w, minAt P z → minAt Q w → Minimum.area Q w = Minimum.area P z / |M.det|) ∧
    ((∃ d : ℚ, (d : ℝ) = M.det) →
      ∀ z w, minAt P z → minAt Q w → sameField (Minimum.area P z) (Minimum.area Q w)) := by
  intro Q
  refine ⟨polar_image M b P h, change_area M b P h, inside M b P h, minAt_iff M b P h,
    change_unique M b P h, value M b P h, ?_⟩
  intro hr z w hz hw
  have he : Minimum.area Q w = Minimum.area Q (act M b z) :=
    (value M b P h z w hz hw).trans (change_area M b P h z).symm
  rw [he]
  exact change_field M b P h hr z

#print axioms Sharp.C1
#print axioms Sharp.Cov.back
end Sharp
