import Results.PlusQMinimum
import Results.Comparison
import Results.GeneralRank
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.Prime

noncomputable section
namespace PolarVolumes.Plus.Quadratic
open Polynomial IntermediateField

set_option maxHeartbeats 1500000

theorem sqrt_irrational : Irrational (Real.sqrt 13) := by
  simpa using (show Nat.Prime 13 by norm_num).irrational_sqrt

theorem irrational_a : Irrational a := by
  rintro ⟨q,hq⟩
  apply sqrt_irrational.ne_rat (q+4)
  push_cast
  unfold a at hq
  linarith

theorem irrational_value : Irrational value := by
  rintro ⟨q,hq⟩
  apply sqrt_irrational.ne_rat ((324*q-46)/13)
  push_cast
  unfold value at hq
  linarith

/-- Monic normalization of 1296 T² - 368 T - 1. -/
def valuePolynomial : ℚ[X] := X^2 - C (368/1296)*X - C (1/1296)

theorem minimal :
    IsIntegral ℚ value ∧ minpoly ℚ value = valuePolynomial ∧
    Irreducible valuePolynomial ∧ Module.finrank ℚ ℚ⟮value⟯ = 2 := by
  have hd : valuePolynomial.natDegree = 2 := by unfold valuePolynomial; compute_degree!
  have hm : valuePolynomial.Monic := by
    show valuePolynomial.coeff valuePolynomial.natDegree = 1
    rw [hd]
    norm_num [valuePolynomial,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X]
  have he : aeval value valuePolynomial = 0 := by
    simp [valuePolynomial,value]
    linear_combination (169/104976)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  have hi : IsIntegral ℚ value := ⟨_,hm,he⟩
  have hlo : 2 ≤ (minpoly ℚ value).natDegree := by
    apply (minpoly.two_le_natDegree_iff hi).mpr
    rintro ⟨q,hq⟩
    apply irrational_value.ne_rat q
    simpa using hq.symm
  have hmin : minpoly ℚ value = valuePolynomial :=
    (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm
      (minpoly.dvd ℚ value he) (by rw [hd]; exact hlo)).symm
  refine ⟨hi,hmin, hmin ▸ minpoly.irreducible hi, ?_⟩
  rw [IntermediateField.adjoin.finrank hi,hmin,hd]

theorem value_field :
    IntermediateField.adjoin ℚ ({x,0} : Set ℝ) = ℚ⟮value⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    refine Set.insert_subset ?_ (Set.singleton_subset_iff.mpr (zero_mem _))
    have hr : x = (324*value-98)/39 := by unfold x a value; ring
    rw [hr]
    exact div_mem (sub_mem (mul_mem (by simp) (mem_adjoin_simple_self ℚ value))
      (by simp)) (by simp)
  · rw [adjoin_simple_le_iff]
    have hx : x ∈ IntermediateField.adjoin ℚ ({x,0} : Set ℝ) := subset_adjoin ℚ _ (by simp)
    have hr : value = (98+39*x)/324 := by unfold x a value; ring
    rw [hr]
    exact div_mem (add_mem (by simp) (mul_mem (by simp) hx)) (by simp)

theorem normalized_fields :
    ℚ⟮2*fan.polarArea center/27⟯ = ℚ⟮fan.polarArea center⟯ ∧
    ℚ⟮2*fan.polarArea center⟯ = ℚ⟮fan.polarArea center⟯ := by
  constructor
  · rw [show 2*fan.polarArea center/27 = fan.polarArea center * algebraMap ℚ ℝ (2/27)
      by norm_num; ring]
    exact adjoin_simple_mul_algebraMap _ _ (by norm_num)
  · rw [show 2*fan.polarArea center = fan.polarArea center * algebraMap ℚ ℝ 2
      by norm_num; ring]
    exact adjoin_simple_mul_algebraMap _ _ (by norm_num)

theorem direction_eq : Comparison.direction center = ![a,0,3] := by
  funext i
  fin_cases i <;> norm_num [Comparison.direction,center,x]
  ring

theorem relations (q : Fin 3 → ℚ) :
    (∑ i, (q i : ℝ) * Comparison.direction center i) = 0 ↔ q 0 = 0 ∧ q 2 = 0 := by
  rw [direction_eq]
  simp only [Fin.sum_univ_succ]
  change (q 0 : ℝ)*a + ((q 1 : ℝ)*0 + ((q 2 : ℝ)*3 + 0)) = 0 ↔ _
  constructor
  · intro h
    by_cases h0 : q 0 = 0
    · rw [h0] at h
      norm_num at h
      exact ⟨h0,h⟩
    · exfalso
      apply irrational_a.ne_rat (-3*q 2/q 0)
      push_cast
      rw [eq_div_iff (by exact_mod_cast h0 : (q 0 : ℝ) ≠ 0)]
      linarith
  · rintro ⟨h0,h2⟩
    simp [h0,h2]

theorem rank_two : GeneralRank.rankQ (Comparison.direction center) = 2 := by
  have hi : LinearIndependent ℚ ![a,(3:ℝ)] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    have ht := (relations ![g 0,0,g 1]).mp (by
      rw [direction_eq]
      simpa [Fin.sum_univ_succ,Rat.smul_def] using hg)
    fin_cases i
    · exact ht.1
    · exact ht.2
  have he : Submodule.span ℚ (Set.range ![a,0,(3:ℝ)]) =
      Submodule.span ℚ (Set.range ![a,(3:ℝ)]) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0,rfl⟩
      · exact zero_mem _
      · exact Submodule.subset_span ⟨1,rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact ⟨0,rfl⟩
      · exact ⟨2,rfl⟩
  rw [direction_eq,GeneralRank.rankQ,he,finrank_span_eq_card hi,Fintype.card_fin]

theorem minimumDegree :
    ∃ z : Area.Plane, z ∈ interior fan.body ∧
      (∀ w ∈ interior fan.body, fan.polarArea z ≤ fan.polarArea w ∧
        (fan.polarArea z = fan.polarArea w ↔ w = z)) ∧
      Comparison.direction z = ![-4+Real.sqrt 13,0,3] ∧
      2*fan.polarArea z/27 = (46+13*Real.sqrt 13)/324 ∧
      GeneralRank.rankQ (Comparison.direction z) = 2 ∧
      IsIntegral ℚ (2*fan.polarArea z/27) ∧
      Module.finrank ℚ ℚ⟮2*fan.polarArea z/27⟯ = 2 ∧
      IntermediateField.adjoin ℚ ({z 0,z 1} : Set ℝ) = ℚ⟮2*fan.polarArea z/27⟯ := by
  obtain ⟨hz,hv,hm,_⟩ := polarMinimum
  refine ⟨center,hz,hm,direction_eq,hv,rank_two,?_⟩
  rw [hv]
  exact ⟨minimal.1,minimal.2.2.2,value_field⟩

#print axioms normalized_fields
#print axioms minimal
#print axioms relations
#print axioms minimumDegree
end PolarVolumes.Plus.Quadratic
