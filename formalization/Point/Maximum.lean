import Point.Classes
import Point.Field

/-! Exact joint degrees at the genuine minimizers, with the original witnesses. -/
noncomputable section
namespace RoundFour
open PolarVolumes.Area RoundTwo IntermediateField Set

/-- Joint degrees at interior minima, with no a priori algebraicity restriction. -/
def pointDegrees (C : Set Plane → Prop) : Set ℕ :=
  {d | ∃ P, C P ∧ ∃ z, Sharp.Cov.minAt P z ∧ jointDegree z = d}

/-- The same polygon and same minimizer realize both degrees in all four classes. -/
def Simultaneous (n : ℕ) (P : Set Plane) (z : Plane) : Prop :=
  Sharp.Witness n P z ∧ Sharp.InClass n false P ∧ integralClass n P ∧ rationalClass n P ∧
    Module.finrank ℚ ℚ⟮Minimum.area P z⟯ = budget n ∧
    FiniteDimensional ℚ (jointField z) ∧ jointDegree z = budget n ∧
    ℚ⟮Minimum.area P z⟯ = jointField z

variable {n : ℕ} {P : Set Plane} {z : Plane}

theorem point_upper (hn : 3 ≤ n) {C : Set Plane → Prop}
    (sub : ∀ Q, C Q → rationalClass n Q) : ∀ d ∈ pointDegrees C, d ≤ budget n := by
  rintro d ⟨Q,hQ,w,⟨hw,hm⟩,rfl⟩
  obtain ⟨s,rfl,hs,hq,hd,hc⟩ := sub Q hQ
  exact (point_degree hs hq hd hn hc w hw hm).2.2.2.1

theorem point_greatest (hn : 3 ≤ n) {C : Set Plane → Prop}
    (sub : ∀ Q, C Q → rationalClass n Q) (hP : C P) (hm : Sharp.Cov.minAt P z)
    (he : jointDegree z = budget n) : IsGreatest (pointDegrees C) (budget n) :=
  ⟨⟨P,hP,z,hm,he⟩,fun d hd => point_upper hn sub d hd⟩

/-- Transfer every historical scalar witness, without moving the polygon or center. -/
theorem witness_joint (hn : 3 ≤ n) (hw : Sharp.Witness n P z) : Simultaneous n P z := by
  have hi := sharp_integral hw.1
  have hr := integral_rational hi
  have hv := hw.2.2.2.2
  refine ⟨hw,unit_primitive hw.1,hi,hr,hv,?_⟩
  obtain ⟨s,rfl,hs,hq,hd,hc⟩ := hr
  obtain ⟨hz,hm⟩ := hw.2.2.1
  obtain ⟨hf,_,hl,hu,he⟩ := point_degree hs hq hd hn hc z hz hm
  exact ⟨hf,le_antisymm hu (hv.symm.trans_le hl),he hv⟩

/-- The joint degree has the same attained maximum on all four historical domains.
The last three conclusions exhibit the unit triangle in its original coordinates. -/
theorem point_maximum (n : ℕ) (hn : 3 ≤ n) :
    IsGreatest (pointDegrees (rationalClass n)) (budget n) ∧
    IsGreatest (pointDegrees (integralClass n)) (budget n) ∧
    IsGreatest (pointDegrees (Sharp.InClass n false)) (budget n) ∧
    IsGreatest (pointDegrees (Sharp.InClass n true)) (budget n) ∧
    (∀ P z, Sharp.Witness n P z → Simultaneous n P z) ∧
    (∃ P z, Simultaneous n P z) ∧
    (budget n : ℤ) = 2*(n:ℤ)^2 - 11*(n:ℤ) + 16 ∧
    Simultaneous 3 (Sharp.hull (Sharp.point (0 : Sharp.Param 0 ℤ))) ![1/3,1/3] ∧
    jointDegree ![1/3,1/3] = 1 ∧
    Minimum.area (Sharp.hull (Sharp.point (0 : Sharp.Param 0 ℤ))) ![1/3,1/3] = 27/2 := by
  obtain ⟨⟨Q,w,hw⟩,ht,harea⟩ := Sharp.attainment n hn
  have h := witness_joint hn hw
  have htri := witness_joint (by decide : 3 ≤ 3) ht
  have hm := hw.2.2.1
  have he := h.2.2.2.2.2.2.1
  exact ⟨point_greatest hn (fun _ hq => hq) h.2.2.2.1 hm he,
    point_greatest hn (fun _ hi => integral_rational hi) h.2.2.1 hm he,
    point_greatest hn (fun _ hp => integral_rational (sharp_integral hp)) h.2.1 hm he,
    point_greatest hn (fun _ hu => integral_rational (sharp_integral hu)) hw.1 hm he,
    fun _ _ => witness_joint hn,⟨Q,w,h⟩,RoundTwoPlus.budgetFormula n hn,
    htri,htri.2.2.2.2.2.2.1,harea⟩

end RoundFour
