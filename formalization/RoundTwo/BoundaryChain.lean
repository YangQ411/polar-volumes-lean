import Mathlib.Algebra.Algebra.Rat
import RoundTwo.CyclicRestriction

noncomputable section
namespace RoundTwo.Boundary
open MvPolynomial Cyclic Finset
variable {k ι : Type} [Field k] [CharZero k] (δ : Derivation ℚ k k) (x : Fin 3 → k)

def fixed (p : MvPolynomial (Fin 3) k) : k :=
  δ (eval x p) - δ (x 0) * eval x (pderiv 0 p) - δ (x 1) * eval x (pderiv 1 p)

theorem fixed_add (p q : MvPolynomial (Fin 3) k) :
    fixed δ x (p+q) = fixed δ x p + fixed δ x q := by
  simp only [fixed,map_add]
  ring

theorem fixed_sub (p q : MvPolynomial (Fin 3) k) :
    fixed δ x (p-q) = fixed δ x p - fixed δ x q := by
  simp only [fixed,map_sub]
  ring

theorem fixed_mul (p q : MvPolynomial (Fin 3) k) :
    fixed δ x (p*q) = fixed δ x p * eval x q + eval x p * fixed δ x q := by
  simp only [fixed,map_mul,Derivation.leibniz,smul_eq_mul,map_add]
  ring

theorem fixed_C (r : k) : fixed δ x (C r) = δ r := by
  simp [fixed]

theorem fixed_zero : fixed δ x 0 = 0 := by simp [fixed]
theorem fixed_one : fixed δ x 1 = 0 := by simp [fixed]

variable [DecidableEq ι]
theorem fixed_sum (s : Finset ι) (f : ι → MvPolynomial (Fin 3) k) :
    fixed δ x (∑ i ∈ s, f i) = ∑ i ∈ s, fixed δ x (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [fixed_zero]
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,fixed_add,ih]

theorem fixed_prod_zero (s : Finset ι) (f : ι → MvPolynomial (Fin 3) k)
    (h : ∀ i ∈ s, fixed δ x (f i) = 0) : fixed δ x (∏ i ∈ s, f i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [fixed_one]
  | @insert i s hi ih =>
    rw [prod_insert hi, fixed_mul, h _ (mem_insert_self _ _), ih (fun j hj => h j (mem_insert_of_mem hj))]
    ring

theorem fixed_L (v : k × k) (hz : δ (x 2) = 0) (h₁ : δ v.1 = 0) (h₂ : δ v.2 = 0) :
    fixed δ x (L v) = 0 := by
  simp [fixed, L, Derivation.leibniz, h₁,h₂,hz]
  ring

theorem tri_der (a b u v : k × k)
    (ha : δ a.1 = b.1 - a.1) (hb : δ a.2 = b.2 - a.2)
    (hu : δ u.1 = 0) (hv : δ u.2 = 0) (hw : δ v.1 = 0) (hy : δ v.2 = 0) :
    δ (tri a u v) = tri b u v - tri a u v := by
  simp [tri,det,Derivation.leibniz,ha,hb,hu,hv,hw,hy]
  ring

variable [Fintype ι] (σ : Equiv.Perm ι) (a b : ι → k × k) (o : ι)

theorem vary_apex (hz : δ (x 2) = 0)
    (ha : δ (a o).1 = (b o).1 - (a o).1) (hb : δ (a o).2 = (b o).2 - (a o).2)
    (hr : ∀ i, i ≠ o → b i = a i ∧ δ (a i).1 = 0 ∧ δ (a i).2 = 0) :
    fixed δ x (Nh σ a o) = eval x (Nh σ b o) - eval x (Nh σ a o) := by
  have hhalf : δ (half k) = 0 := by
    exact δ.map_algebraMap _
  rw [Nh,Nh,fixed_mul,fixed_C,hhalf,zero_mul,zero_add,map_mul,map_mul,← mul_sub,
    fixed_sum,map_sum,map_sum,← sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = o
  · subst i
    simp [triangleTerm,(tri_repeat _ _).1,fixed_zero]
  by_cases hj : σ i = o
  · simp [triangleTerm,hj,(tri_repeat _ _).2.1,fixed_zero]
  have hp : (∏ k ∈ (omitPair i (σ i)).erase o, L (b k)) =
      ∏ k ∈ (omitPair i (σ i)).erase o, L (a k) :=
    Finset.prod_congr rfl (fun j h => congrArg L (hr j (mem_erase.mp h).1).1)
  have hq : fixed δ x (∏ k ∈ (omitPair i (σ i)).erase o, L (a k)) = 0 := by
    apply fixed_prod_zero
    intro j h
    exact fixed_L δ x _ hz (hr j (mem_erase.mp h).1).2.1 (hr j (mem_erase.mp h).1).2.2
  rw [triangleTerm,triangleTerm, hp, (hr i hi).1, (hr _ hj).1, fixed_mul,fixed_C,hq,
    tri_der δ _ _ _ _ ha hb (hr i hi).2.1 (hr i hi).2.2 (hr _ hj).2.1 (hr _ hj).2.2,
    map_mul,map_mul,eval_C,eval_C]
  ring

end RoundTwo.Boundary
