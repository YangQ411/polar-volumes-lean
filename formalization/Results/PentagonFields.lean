import Results.PentagonDegree
import Results.PentagonExact

/-! The pentagon coordinates, exact rational value and rational linear independence. -/
namespace PolarVolumes.PentagonFields
open Polynomial IntermediateField PolarVolumes.PentagonExact

noncomputable section

theorem degree (x : ℝ) (hx : elim x = 0) :
    IsIntegral ℚ x ∧ Module.finrank ℚ ℚ⟮x⟯ = 11 :=
  PentagonDegree.root_degree x hx

theorem separating (x : ℝ) (hx : elim x = 0) (f : ℚ[X]) (hd : f.natDegree ≤ 9)
    (hz : aeval x f = 0) : f = 0 := by
  by_contra h
  obtain ⟨hi, he⟩ := degree x hx
  rw [IntermediateField.adjoin.finrank hi] at he
  have bound := natDegree_le_of_dvd (minpoly.dvd ℚ x hz) h
  omega

def pointRel (u v w : ℚ) : ℚ[X] :=
  C (u*(-13476) + v*(0) + w*(-1200)) * X^0 +
  C (u*(19166) + v*(-13476) + w*(8312)) * X^1 +
  C (u*(84688) + v*(19166) + w*(7312)) * X^2 +
  C (u*(113896) + v*(84688) + w*(-7360)) * X^3 +
  C (u*(51113) + v*(113896) + w*(-2678)) * X^4 +
  C (u*(-43841) + v*(51113) + w*(-6596)) * X^5 +
  C (u*(-52410) + v*(-43841) + w*(-17889)) * X^6 +
  C (u*(-20736) + v*(-52410) + w*(25119)) * X^7 +
  C (u*(19440) + v*(-20736) + w*(-5670)) * X^8 +
  C (u*(0) + v*(19440) + w*(0)) * X^9

def valueRel (u v : ℚ) : ℚ[X] :=
  C (u*(176400) + v*(-4382)) * X^0 +
  C (u*(-307440) + v*(-48179)) * X^1 +
  C (u*(-2354352) + v*(360756)) * X^2 +
  C (u*(765852) + v*(-871282)) * X^3 +
  C (u*(2186827) + v*(1266566)) * X^4 +
  C (u*(-3081392) + v*(5923596)) * X^5 +
  C (u*(-1310925) + v*(2427408)) * X^6 +
  C (u*(2402352) + v*(-1609632)) * X^7 +
  C (u*(-74547) + v*(-1224720)) * X^8

theorem point_eval (x : ℝ) (u v w : ℚ) :
    aeval x (pointRel u v w) = u*numB x + v*x*numB x + w*numA x := by
  simp [pointRel, numB, numA]
  ring

theorem value_eval (x : ℝ) (u v : ℚ) :
    aeval x (valueRel u v) = u*numD x + v*numC x := by
  simp [valueRel, numC, numD]
  ring

theorem point_independent (x : ℝ) (hx : elim x = 0) (hb : numB x ≠ 0)
    (u v w : ℚ) (h : (u : ℝ) + v*x + w*(numA x/numB x) = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have z : aeval x (pointRel u v w) = 0 := by
    rw [point_eval]
    field_simp at h
    linarith only [h]
  have hd : (pointRel u v w).natDegree ≤ 9 := by unfold pointRel; compute_degree!
  have hh := separating x hx _ hd z
  have a := congrArg (fun f : ℚ[X] => f.coeff 0) hh
  have b := congrArg (fun f : ℚ[X] => f.coeff 1) hh
  have c := congrArg (fun f : ℚ[X] => f.coeff 2) hh
  simp only [pointRel, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero] at a b c
  norm_num at a b c
  exact ⟨by linarith only [a,b,c], by linarith only [a,b,c], by linarith only [a,b,c]⟩

theorem value_irrational (x : ℝ) (hx : elim x = 0) (hd : numD x ≠ 0) :
    numC x / numD x ∉ (⊥ : IntermediateField ℚ ℝ) := by
  intro h
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp h
  have hqe : (q : ℝ) * numD x = numC x := (eq_div_iff hd).mp (by simpa using hq)
  have z : aeval x (valueRel q (-1)) = 0 := by
    rw [value_eval]
    push_cast
    linarith only [hqe]
  have hn : (valueRel q (-1)).natDegree ≤ 9 := by unfold valueRel; compute_degree!
  have hh := separating x hx _ hn z
  have a := congrArg (fun f : ℚ[X] => f.coeff 0) hh
  have b := congrArg (fun f : ℚ[X] => f.coeff 1) hh
  simp only [valueRel, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero] at a b
  norm_num at a b
  linarith only [a,b]

theorem point_mem (x : ℝ) : numA x / numB x ∈ ℚ⟮x⟯ := by
  rw [IntermediateField.mem_adjoin_simple_iff]
  refine ⟨pointRel 0 0 1, pointRel 1 0 0, ?_⟩
  rw [point_eval,point_eval]
  norm_num

theorem value_mem (x : ℝ) : numC x / numD x ∈ ℚ⟮x⟯ := by
  rw [IntermediateField.mem_adjoin_simple_iff]
  refine ⟨valueRel 0 1, valueRel 1 0, ?_⟩
  rw [value_eval,value_eval]
  norm_num

theorem value_field (x : ℝ) (hx : elim x = 0) (hd : numD x ≠ 0) :
    ℚ⟮numC x / numD x⟯ = ℚ⟮x⟯ ∧ Module.finrank ℚ ℚ⟮numC x / numD x⟯ = 11 := by
  have le : ℚ⟮numC x / numD x⟯ ≤ ℚ⟮x⟯ := adjoin_simple_le_iff.mpr (value_mem x)
  obtain ⟨hi,he⟩ := degree x hx
  let _ := IntermediateField.adjoin.finiteDimensional hi
  have dvd := finrank_dvd_of_le_right le
  rw [he] at dvd
  have h11 : Module.finrank ℚ ℚ⟮numC x / numD x⟯ = 11 :=
    ((Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp dvd).resolve_left
      (fun heq => value_irrational x hx hd (finrank_adjoin_simple_eq_one_iff.mp heq))
  exact ⟨IntermediateField.eq_of_le_of_finrank_eq le (h11.trans he.symm), h11⟩

theorem coordinate_field (x : ℝ) :
    IntermediateField.adjoin ℚ ({x,numA x / numB x} : Set ℝ) = ℚ⟮x⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    exact Set.insert_subset (mem_adjoin_simple_self ℚ x) (Set.singleton_subset_iff.mpr (point_mem x))
  · rw [adjoin_simple_le_iff]
    exact subset_adjoin ℚ _ (by simp)

theorem rational_minimum_degree :
    ∃ x y V : ℝ, x ∈ isolator ∧ elim x = 0 ∧ y = numA x / numB x ∧ V = numC x / numD x ∧
    slacksPositive x y ∧ rationalArea x y = V ∧
    (∀ a b, slacksPositive a b → V ≤ rationalArea a b ∧
      (V = rationalArea a b → a = x ∧ b = y)) ∧
    (∀ u v w : ℚ, (u : ℝ) + v*x + w*y = 0 → u = 0 ∧ v = 0 ∧ w = 0) ∧
    IntermediateField.adjoin ℚ ({x,y} : Set ℝ) = ℚ⟮V⟯ ∧
    IsIntegral ℚ V ∧ Module.finrank ℚ ℚ⟮V⟯ = 11 := by
  obtain ⟨x,hx,he⟩ := root_exists
  obtain ⟨_,_,hb,hd,_,_⟩ := box x hx
  obtain ⟨hs,hv,hm⟩ := at_root x hx he
  obtain ⟨hf,h11⟩ := value_field x he hd.ne'
  refine ⟨x,_,_,hx,he,rfl,rfl,hs,hv,hm,point_independent x he hb.ne',
    (coordinate_field x).trans hf.symm,?_,h11⟩
  let _ := IntermediateField.adjoin.finiteDimensional (degree x he).1
  let y : ℚ⟮x⟯ := ⟨_,value_mem x⟩
  exact (IntermediateField.isIntegral_iff (x := y)).mp (Algebra.IsIntegral.isIntegral y)

end
end PolarVolumes.PentagonFields
