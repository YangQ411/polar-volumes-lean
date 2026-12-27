import Results.PlusOMinimum
import Results.PlusODegree
import Results.GeneralRank
import Results.Comparison

/-! The normalized polar value has its own irreducible octic. Its field
lies in the first-coordinate field and has equal degree. A separate
degree-five relation test certifies the rational rank of the direction. -/

noncomputable section
namespace PolarVolumes.Plus.Octic
open Polynomial IntermediateField
open Analytic.LinkIntegral

/-- Every root in the specified interval gives the same minimum, and
its first coordinate recovers the root. -/
theorem isolated_root : ∃! x, x ∈ interval ∧ elim x = 0 := by
  obtain ⟨x, hi, hx⟩ := exists_root
  refine ⟨x, ⟨hi, hx⟩, ?_⟩
  rintro y ⟨hj, hy⟩
  have a := (at_root x hi hx).1
  have b := (at_root y hj hy).1
  have he := (a.2 _ b.1).2.mp (le_antisymm (a.2 _ b.1).1 (b.2 _ a.1).1)
  have h : y / 3 = x / 3 := congrFun he 0
  linarith

/-- A rational affine dependence of the two frequencies, multiplied by
the common denominator. Coefficients are ordered from 0 to 5. -/
def pointRel (u v w : ℚ) : ℚ[X] :=
  C (u*136746 + w*177336) * X^0 +
  C (u*32136 + v*136746 + w*48222) * X^1 +
  C (u*(-21227) + v*32136 + w*(-163896)) * X^2 +
  C (u*(-5160) + v*(-21227) + w*(-91484)) * X^3 +
  C (u*(-144) + v*(-5160) + w*(-11567)) * X^4 +
  C (v*(-144)) * X^5

theorem point_eval (x : ℝ) (u v w : ℚ) :
    aeval x (pointRel u v w) = u*denC x + v*x*denC x + w*numB x := by
  simp [pointRel, denC, numB]
  ring

theorem point_independent (x : ℝ) (hx : elim x = 0) (hc : denC x ≠ 0)
    (u v w : ℚ) (h : (u : ℝ) + v*x + w*(numB x/denC x) = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have z : aeval x (pointRel u v w) = 0 := by
    rw [point_eval]
    field_simp at h
    linarith only [h]
  have hd : (pointRel u v w).natDegree ≤ 5 := by unfold pointRel; compute_degree!
  have hh : pointRel u v w = 0 := by
    by_contra hn
    obtain ⟨hi, he⟩ := Coord.root_degree x hx
    rw [IntermediateField.adjoin.finrank hi] at he
    have bound := natDegree_le_of_dvd (minpoly.dvd ℚ x z) hn
    omega
  have a := congrArg (fun f : ℚ[X] => f.coeff 0) hh
  have b := congrArg (fun f : ℚ[X] => f.coeff 1) hh
  have c := congrArg (fun f : ℚ[X] => f.coeff 2) hh
  simp only [pointRel, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero] at a b c
  norm_num at a b c
  exact ⟨by linarith only [a,b,c], by linarith only [a,b,c], by linarith only [a,b,c]⟩

theorem directionRank (x : ℝ) (hx : elim x = 0) (hc : denC x ≠ 0) :
    GeneralRank.rankQ (Comparison.direction (center x)) = 3 := by
  apply GeneralRank.pentagon_rank (center x 0) (center x 1)
  intro u v w h
  change (u : ℝ) + v*(x/3) + w*((numB x/denC x)/3) = 0 at h
  obtain ⟨hu,hv,hw⟩ := point_independent x hx hc (3*u) v w (by
    push_cast
    linarith only [h])
  exact ⟨by linarith only [hu],hv,hw⟩

theorem point_mem (x : ℝ) : numB x / denC x ∈ ℚ⟮x⟯ := by
  rw [IntermediateField.mem_adjoin_simple_iff]
  refine ⟨pointRel 0 0 1, pointRel 1 0 0, ?_⟩
  rw [point_eval, point_eval]
  norm_num

theorem value_mem (x : ℝ) : numU x / denV x ∈ ℚ⟮x⟯ := by
  rw [IntermediateField.mem_adjoin_simple_iff]
  refine ⟨-110160*X^4 - 620397*X^3 + 872765*X^2 + 9051079*X + 12308208,
    2217342*X^4 + 8232615*X^3 - 8215452*X^2 - 12691161*X + 56127168, ?_⟩
  simp [numU, denV, map_ofNat]

theorem coordinateField (x : ℝ) :
    IntermediateField.adjoin ℚ ({center x 0,center x 1} : Set ℝ) = ℚ⟮x⟯ := by
  change IntermediateField.adjoin ℚ ({x/3,(numB x/denC x)/3} : Set ℝ) = ℚ⟮x⟯
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    exact Set.insert_subset (div_mem (mem_adjoin_simple_self ℚ x) (by simp))
      (Set.singleton_subset_iff.mpr (div_mem (point_mem x) (by simp)))
  · rw [adjoin_simple_le_iff]
    have h : x/3 ∈ IntermediateField.adjoin ℚ ({x/3,(numB x/denC x)/3} : Set ℝ) :=
      subset_adjoin ℚ _ (by simp)
    have h' := mul_mem h (show (3:ℝ) ∈ IntermediateField.adjoin ℚ
      ({x/3,(numB x/denC x)/3} : Set ℝ) by simp)
    rwa [div_mul_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)] at h'

theorem valueField (x : ℝ) (hx : elim x = 0) (hv : 0 < denV x) :
    ℚ⟮numU x / denV x⟯ = ℚ⟮x⟯ := by
  obtain ⟨hi,he⟩ := Coord.root_degree x hx
  let _ := IntermediateField.adjoin.finiteDimensional hi
  apply IntermediateField.eq_of_le_of_finrank_eq
  · exact adjoin_simple_le_iff.mpr (value_mem x)
  · exact (Value.root_degree _ (vol_zero x hx hv)).2.trans he.symm

theorem minimumDegree :
    ∃ x ∈ interval, elim x = 0 ∧ PolarMinimum fan (center x) ∧
      2*fan.polarArea (center x)/27 = numU x / denV x ∧
      GeneralRank.rankQ (Comparison.direction (center x)) = 3 ∧
      IsIntegral ℚ (2*fan.polarArea (center x)/27) ∧
      Module.finrank ℚ ℚ⟮2*fan.polarArea (center x)/27⟯ = 8 ∧
      IntermediateField.adjoin ℚ ({center x 0,center x 1} : Set ℝ) =
        ℚ⟮2*fan.polarArea (center x)/27⟯ := by
  obtain ⟨x,hi,hx,hm,he⟩ := polarMinimum.1
  obtain ⟨hc,hv,_⟩ := box x hi
  refine ⟨x,hi,hx,hm,he,directionRank x hx hc.ne',?_⟩
  rw [he]
  obtain ⟨hint,hdeg⟩ := Value.root_degree (numU x / denV x) (vol_zero x hx hv)
  exact ⟨hint,hdeg,(coordinateField x).trans (valueField x hx hv).symm⟩

#print axioms minimumDegree
end PolarVolumes.Plus.Octic
