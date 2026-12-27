import RoundTwo.CyclicDegree
import RoundTwo.Rank

/-! # Ternary forms and their two binary specializations -/

noncomputable section
namespace RoundTwo.Affine
open MvPolynomial Cyclic Rank
variable {K : Type} [Field K] {d : ℕ}
local notation "T" => MvPolynomial (Fin 3) K
local notation "B" => MvPolynomial (Fin 2) K

/-- Restriction to the line Z=0. -/
def leading : T →+* B := eval₂Hom C ![X 0,X 1,0]

def includeXY : B →+* T := eval₂Hom C ![X 0,X 1]

theorem retract (q : B) : leading (includeXY q) = q ∧ Zchart (includeXY q) = q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [leading,includeXY,Zchart]
  | add p q hp hq => simp only [map_add,hp.1,hp.2,hq.1,hq.2,and_self]
  | mul_X p i hp =>
    simp only [map_mul,hp.1,hp.2]
    fin_cases i <;> simp [leading,includeXY,Zchart]

theorem leading_hom {p : T} (hp : p.IsHomogeneous d) : (leading p).IsHomogeneous d := by
  have h (i : Fin 3) : (![X 0,X 1,0] i : B).IsHomogeneous 1 := by
    fin_cases i
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  simpa only [one_mul] using! hp.eval₂ C ![X 0,X 1,0] (fun r => isHomogeneous_C _ r) h

theorem include_hom {q : B} (hq : q.IsHomogeneous d) : (includeXY q).IsHomogeneous d := by
  have h (i : Fin 2) : (![X 0,X 1] i : T).IsHomogeneous 1 := by
    fin_cases i <;> exact isHomogeneous_X _ _
  simpa only [one_mul] using! hq.eval₂ C ![X 0,X 1] (fun r => isHomogeneous_C _ r) h

theorem sub_restrict (p : T) : X 2 ∣ p - includeXY (leading p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [includeXY,leading]
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    have hi : X 2 ∣ (X i : T) - includeXY (leading (X i)) := by
      fin_cases i <;> simp [leading,includeXY]
    rw [map_mul,map_mul,show p * X i - includeXY (leading p) * includeXY (leading (X i)) =
      p * (X i - includeXY (leading (X i))) + (p - includeXY (leading p)) * includeXY (leading (X i)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hi _) (dvd_mul_of_dvd_left hp _)

theorem ker_leading {p : T} : leading p = 0 ↔ X 2 ∣ p := by
  constructor
  · intro h
    simpa only [h,map_zero,sub_zero] using sub_restrict p
  · rintro ⟨q,rfl⟩
    simp [leading]

theorem split {p : T} (hp : p.IsHomogeneous (d+1)) :
    ∃ q : T, q.IsHomogeneous d ∧ p = includeXY (leading p) + X 2 * q := by
  obtain ⟨q,hq⟩ := sub_restrict p
  have h : (X 2 * q).IsHomogeneous (d+1) := by
    rw [← hq]
    exact hp.sub (include_hom (leading_hom hp))
  exact ⟨q,by simpa using cofactor_homogeneous (isHomogeneous_X _ _) (X_ne_zero _) h (by omega),
    (sub_eq_iff_eq_add'.mp hq)⟩

theorem exact_degree {p : T} (hp : p.IsHomogeneous d) (hz : leading p ≠ 0) :
    (Zchart p).totalDegree = d := by
  cases d with
  | zero => exact Nat.eq_zero_of_le_zero (degree_Zchart hp)
  | succ d =>
    obtain ⟨q,hq,he⟩ := split hp
    have hx : Zchart (X 2 : T) = 1 := by simp [Zchart]
    have h' := congrArg (Zchart (R := K)) he
    rw [map_add,map_mul,hx,one_mul,(retract _).2] at h'
    rw [h',totalDegree_add_eq_left_of_totalDegree_lt,(leading_hom hp).totalDegree hz]
    rw [(leading_hom hp).totalDegree hz]
    exact Nat.lt_succ_of_le (degree_Zchart hq)

theorem injective_zero {p : T} (hp : p.IsHomogeneous d) (he : Zchart p = 0) : p = 0 := by
  induction d generalizing p with
  | zero =>
    have hc := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hp)
    rw [hc] at he ⊢
    simpa [Zchart] using he
  | succ d ih =>
    have h0 : leading p = 0 := by
      by_contra hn
      have := exact_degree hp hn
      simp [he] at this
    obtain ⟨q,hq,eq⟩ := split hp
    rw [h0,map_zero,zero_add] at eq
    rw [eq,map_mul,show Zchart (X 2 : T) = 1 by simp [Zchart],one_mul] at he
    rw [eq,ih hq he,mul_zero]

theorem pad {k : ℕ} {p : T} (hp : p.IsHomogeneous d) (hk : d ≤ k) :
    (X 2 ^ (k-d) * p).IsHomogeneous k ∧ Zchart (X 2 ^ (k-d) * p) = Zchart p := by
  constructor
  · simpa only [Nat.sub_add_cancel hk] using (isHomogeneous_X_pow 2 (k-d)).mul hp
  · simp [Zchart]

theorem lift_binary (q : B) : ∃ (k : ℕ) (p : T), p.IsHomogeneous k ∧ Zchart p = q := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,isHomogeneous_C _ _,by simp [Zchart]⟩
  | add p q hp hq =>
    obtain ⟨i,f,hf,rfl⟩ := hp
    obtain ⟨j,g,hg,rfl⟩ := hq
    obtain ⟨hf',ef⟩ := pad hf (le_max_left i j)
    obtain ⟨hg',eg⟩ := pad hg (le_max_right i j)
    exact ⟨_,_,hf'.add hg',by rw [map_add,ef,eg]⟩
  | mul_X p i hp =>
    obtain ⟨k,f,hf,rfl⟩ := hp
    exact ⟨_,_,hf.mul (include_hom (isHomogeneous_X _ i)),by rw [map_mul,(retract _).2]⟩

end RoundTwo.Affine
