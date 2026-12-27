import Wach.Surface
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

noncomputable section
namespace Wach.Table
open MvPolynomial
variable {K : Type*} [Field K]
abbrev Poly (K : Type*) [Field K] := MvPolynomial (Fin 4) K
def outer4 {R : Type*} [CommRing R] (d : R) (x : Cells R) : Cells R :=
  ![x 0*x 2,x 1*x 2,d*x 1*x 3,x 0*x 3]
theorem outer_quad (d : K) (x : Cells K) : quad d (outer4 d x) := by
  simp [quad,outer4]; ring

theorem factor_quad {d : K} (hd : d ≠ 0) {p : Cells K} (hp : quad d p) :
    ∃ z, outer4 d z = p := by
  unfold quad at hp
  by_cases h : p 0 = 0
  · rw [h,zero_mul] at hp
    by_cases a : p 1 = 0
    · refine ⟨![p 3,p 2/d,0,1],?_⟩
      funext i
      fin_cases i <;> simp [outer4,h,a] <;> field_simp
    · have b := (mul_eq_zero.mp hp.symm).resolve_left (mul_ne_zero hd a)
      refine ⟨![0,1,p 1,p 2/d],?_⟩
      funext i
      fin_cases i <;> simp [outer4,h,b] <;> field_simp
  · refine ⟨![p 0,p 1,1,p 3/p 0],?_⟩
    funext i
    fin_cases i <;> simp [outer4] <;> field_simp
    <;> linear_combination -hp

def pull (d : K) (f : Poly K) : Poly K :=
  eval₂ C (outer4 (C d) X) f

theorem epull (d : K) (f : Poly K) (x : Cells K) :
    eval x (pull d f) = eval (outer4 d x) f := by
  have e : (fun i => eval x (outer4 (C d) X i)) = outer4 d x := by
    funext i
    fin_cases i <;> simp [outer4]
  unfold pull
  have hc : (eval x).comp (C : K →+* Poly K) = RingHom.id K := by
    ext a; simp
  rw [eval_eval₂,e,hc]
  rfl

def vanishes (d : K) (f : Poly K) := ∀ p, quad d p → eval p f = 0

theorem vpull [Infinite K] {d : K} (hd : d ≠ 0) (f : Poly K) :
    vanishes d f ↔ pull d f = 0 := by
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [epull,h _ (outer_quad _ _),map_zero]
  · intro e p hp
    obtain ⟨x,rfl⟩ := factor_quad hd hp
    rw [← epull,e,map_zero]

theorem conePrime [Infinite K] {d : K} (hd : d ≠ 0) (f g : Poly K)
    (h : vanishes d (f*g)) : vanishes d f ∨ vanishes d g := by
  rw [vpull hd,vpull hd,← mul_eq_zero]
  apply MvPolynomial.funext
  intro x
  rw [map_mul,epull,epull,← map_mul,h _ (outer_quad _ _),map_zero]

end Wach.Table
