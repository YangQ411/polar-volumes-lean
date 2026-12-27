import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
namespace Wach.Node
variable {K : Type*} [Field K]

def F (A C q a u v : K) := v*(q*A*u-a*(A*u+C*v))
def G (A C q b u v : K) := u*(q*C*v-b*(A*u+C*v))

theorem commonDirection {A C q a b : K}
    (hA : A ≠ 0) (hC : C ≠ 0) (hq : q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ F A C q a u v = 0 ∧ G A C q b u v = 0) ↔ q=a+b := by
  constructor
  · rintro ⟨u,v,h,ef,eg⟩
    unfold F at ef
    unfold G at eg
    have hu : u ≠ 0 := by
      intro hu
      subst u
      have hv := h.resolve_left (not_not.mpr rfl)
      simp [hv, ha, hC] at ef
    have hv : v ≠ 0 := by
      intro hv
      subst v
      simp [hu, hb, hA] at eg
    have f := (mul_eq_zero.mp ef).resolve_left hv
    have g := (mul_eq_zero.mp eg).resolve_left hu
    have hn : A*u+C*v ≠ 0 := by
      intro hn
      rw [hn,mul_zero,sub_zero] at f
      exact mul_ne_zero (mul_ne_zero hq hA) hu f
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (q-(a+b))*(A*u+C*v) = 0 by linear_combination f+g)).resolve_right hn
  · rintro rfl
    refine ⟨a*C,b*A,Or.inl (mul_ne_zero ha hC),?_,?_⟩
    · unfold F; ring
    · unfold G; ring

theorem resonantCombination (A C a b u v h k : K) :
    u * (F A C (a+b) a u v - u*v*(A*u+C*v)*h) +
    v * (G A C (a+b) b u v - u*v*(A*u+C*v)*k) =
      -u*v*(A*u+C*v)*(u*h+v*k) := by
  unfold F G
  ring

theorem transverse {A C a b h k : K}
    (hA : A ≠ 0) (hC : C ≠ 0) (hq : a+b ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : a*C*h+b*A*k ≠ 0) :
    let u := a*C
    let v := b*A;
    -u*v*(A*u+C*v)*(u*h+v*k) ≠ 0 := by
  dsimp
  rw [show A*(a*C)+C*(b*A) = A*C*(a+b) by ring]
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha hC)) (mul_ne_zero hb hA))
    (mul_ne_zero (mul_ne_zero hA hC) hq)) ht

end Wach.Node
