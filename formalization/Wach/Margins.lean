import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Wach.Margins
variable {K : Type*} [Field K] [CharZero K]

def eqn (d r s t : K) := t*(1-r-s+t) - d*(r-t)*(s-t)
def lin (d r s : K) := 1+(d-1)*(r+s)
def delta (d r s : K) := discrim (1-d) (lin d r s) (-d*r*s)
def good (d r s : K) : Prop :=
  d ≠ 0 ∧ r ≠ 0 ∧ s ≠ 0 ∧ 1-r ≠ 0 ∧ 1-s ≠ 0 ∧ delta d r s ≠ 0

theorem expand (d r s t : K) :
    eqn d r s t = (1-d)*(t*t)+lin d r s*t+ -d*r*s := by
  unfold eqn lin
  ring

theorem half (d : K) (hd : d ≠ 0) : good d (1/2) (1/2) := by
  have e : delta d (1/2) (1/2) = d := by unfold delta discrim lin; ring
  unfold good
  rw [e]
  refine ⟨hd, ?_, ?_, ?_, ?_, hd⟩ <;> norm_num

theorem linear (r s t : K) : eqn 1 r s t = 0 ↔ t = r*s := by
  rw [show eqn 1 r s t = t-r*s by unfold eqn; ring, sub_eq_zero]

theorem valid {d r s t : K} (g : good d r s) (e : eqn d r s t = 0) :
    t ≠ 0 ∧ r-t ≠ 0 ∧ s-t ≠ 0 ∧ 1-r-s+t ≠ 0 := by
  obtain ⟨hd,hr,hs,hr',hs',_⟩ := g
  unfold eqn at e
  refine ⟨?_,?_,?_,?_⟩
  · intro ht
    subst t
    simp [hd,hr,hs] at e
  · intro ht
    apply mul_ne_zero hr hs'
    rw [sub_eq_zero.mp ht] at e ⊢
    linear_combination e
  · intro ht
    apply mul_ne_zero hs hr'
    rw [sub_eq_zero.mp ht] at e ⊢
    linear_combination e
  · intro ht
    have t' : t = r+s-1 := by linear_combination ht
    rw [t'] at e
    apply mul_ne_zero (mul_ne_zero hd hs') hr'
    linear_combination -e

theorem simple {d r s t : K} (g : good d r s) (e : eqn d r s t = 0) :
    2*(1-d)*t+lin d r s ≠ 0 := by
  rw [expand] at e
  have he := discrim_eq_sq_of_quadratic_eq_zero e
  intro h
  apply g.2.2.2.2.2
  unfold delta
  rw [he, h, zero_pow (by decide : 2 ≠ 0)]

theorem two [IsAlgClosed K] {d r s : K} (hd : d ≠ 1) (g : good d r s) :
    ∃ x y : K, x ≠ y ∧ ∀ t, eqn d r s t = 0 ↔ t=x ∨ t=y := by
  have ha : 1-d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (delta d r s) (by decide : 0 < 2)
  rw [sq] at hz
  have hd2 : (2:K)*(1-d) ≠ 0 := mul_ne_zero (by norm_num) ha
  refine ⟨(-lin d r s+z)/(2*(1-d)),(-lin d r s-z)/(2*(1-d)),?_,?_⟩
  · intro h
    have h' := (div_left_inj' hd2).mp h
    have hz0 : z = 0 := by linear_combination h' / 2
    apply g.2.2.2.2.2
    rw [← hz, hz0, mul_zero]
  · intro t
    rw [expand]
    exact quadratic_eq_zero_iff ha hz.symm t

end Wach.Margins
