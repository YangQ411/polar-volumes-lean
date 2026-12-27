import RoundTwo.Bound
import Mathlib.RingTheory.Algebraic.Integral

/-! # Rational normalization of the scalar field of the minimum -/
noncomputable section
namespace RoundTwo.Transfer
open IntermediateField PolarVolumes.Area RoundTwo.Polygon

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem rescale (v : K) (c : ℚ) (hc : c ≠ 0) :
    ℚ⟮v⟯ = ℚ⟮algebraMap ℚ K c * v⟯ ∧
    Module.finrank ℚ ℚ⟮v⟯ = Module.finrank ℚ ℚ⟮algebraMap ℚ K c * v⟯ ∧
    (IsAlgebraic ℚ v ↔ IsAlgebraic ℚ (algebraMap ℚ K c * v)) := by
  have back : algebraMap ℚ K c⁻¹ * (algebraMap ℚ K c * v) = v := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
  have e : ℚ⟮v⟯ = ℚ⟮algebraMap ℚ K c * v⟯ := by
    apply le_antisymm
    · apply adjoin_simple_le_iff.mpr
      have hm := ℚ⟮algebraMap ℚ K c * v⟯.mul_mem
        (IntermediateField.algebraMap_mem _ c⁻¹) (mem_adjoin_simple_self ℚ (algebraMap ℚ K c * v))
      rwa [back] at hm
    · exact adjoin_simple_le_iff.mpr
        (ℚ⟮v⟯.mul_mem (IntermediateField.algebraMap_mem _ c) (mem_adjoin_simple_self _ _))
  refine ⟨e, congrArg (fun F : IntermediateField ℚ K => Module.finrank ℚ F) e, ?_, ?_⟩
  · intro h
    rw [← Algebra.smul_def]
    exact h.smul c
  · intro h
    have hh := h.smul c⁻¹
    rwa [Algebra.smul_def, back] at hh

variable {n : ℕ} {v : ℝ}

theorem bound (h : Bound.Conclusion n v) (c : ℚ) (hc : c ≠ 0) :
    Bound.Conclusion n (algebraMap ℚ ℝ c * v) := by
  obtain ⟨_,hr,ha⟩ := rescale v c hc
  have a := ha.mp h.2.1
  have r := hr.ge.trans h.2.2.2.2
  have d := (IntermediateField.adjoin.finrank a.isIntegral).symm.trans_le r
  exact ⟨⟨_,minpoly.ne_zero a.isIntegral,d,minpoly.aeval _ _,dvd_refl _⟩,a,d,
    IntermediateField.adjoin.finiteDimensional a.isIntegral,r⟩

def Normalized (n : ℕ) (v : ℝ) : Prop :=
  ℚ⟮v⟯ = ℚ⟮2*v⟯ ∧ ℚ⟮2*v⟯ = ℚ⟮2*v/27⟯ ∧
  Module.finrank ℚ ℚ⟮v⟯ = Module.finrank ℚ ℚ⟮2*v⟯ ∧
  Module.finrank ℚ ℚ⟮2*v⟯ = Module.finrank ℚ ℚ⟮2*v/27⟯ ∧
  Bound.Conclusion n v ∧ Bound.Conclusion n (2*v) ∧ Bound.Conclusion n (2*v/27)

theorem normalized (h : Bound.Conclusion n v) : Normalized n v := by
  have a := rescale v 2 (by norm_num)
  have b := rescale (2*v) (1/27) (by norm_num)
  have c := bound h 2 (by norm_num)
  have ht : algebraMap ℚ ℝ 2 * v = 2*v := by rw [map_ofNat]
  have hs : algebraMap ℚ ℝ (1/27) * (2*v) = 2*v/27 := by
    rw [map_div₀, map_one, map_ofNat, div_mul_eq_mul_div, one_mul]
  rw [ht] at a c
  rw [hs] at b
  have d := bound c (1/27) (by norm_num)
  rw [hs] at d
  exact ⟨a.1,b.1,a.2.1,b.2.1,h,c,d⟩

theorem R9b_SCALE {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    (∃! z, z ∈ interior (convexHull ℝ s) ∧
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z) ∧
    ∀ z ∈ interior (convexHull ℝ s),
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z →
        0 < Minimum.area (convexHull ℝ s) z ∧ Normalized n (Minimum.area (convexHull ℝ s) z) := by
  obtain ⟨hu,h⟩ := Bound.R8d_BOUND hs hq hd hn count
  refine ⟨hu,?_⟩
  intro z hz hm
  obtain ⟨hp,hb⟩ := h z hz hm
  exact ⟨hp,normalized hb⟩

end RoundTwo.Transfer
