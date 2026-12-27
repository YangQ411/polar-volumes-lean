import RoundTwo.Cyclic
import Mathlib.RingTheory.Ideal.Span

/-! # An exact ideal certificate at a transverse node

Two ambient derivatives act by an invertible coefficient matrix on the
line generators (or their squares). The adjugate clears all denominators.
-/
noncomputable section
namespace RoundTwo.DNode
open MvPolynomial Cyclic

variable {k : Type} [Field k]
local notation "S" => MvPolynomial (Fin 2) k

def Cert (I J : Ideal S) (x : Fin 2 → k) : Prop :=
  I ≤ J ∧ ∃ T, eval x T ≠ 0 ∧ ∀ f ∈ J, T * f ∈ I

theorem by_matrix {E F u v A B C' D : S} {x : Fin 2 → k}
    (e : E = A*u + B*v) (f : F = C'*u + D*v)
    (hne : eval x (A*D-B*C') ≠ 0) :
    Cert (Ideal.span {E,F}) (Ideal.span {u,v}) x := by
  refine ⟨Ideal.span_le.mpr ?_, A*D-B*C', hne, ?_⟩
  · rintro z (rfl | hz)
    · exact Ideal.mem_span_pair.mpr ⟨A,B,e.symm⟩
    · rw [Set.mem_singleton_iff] at hz
      subst z
      exact Ideal.mem_span_pair.mpr ⟨C',D,f.symm⟩
  · intro z hz
    obtain ⟨p,q,rfl⟩ := Ideal.mem_span_pair.mp hz
    apply Ideal.mem_span_pair.mpr
    refine ⟨p*D-q*C', q*A-p*B, ?_⟩
    rw [e,f]
    ring

def equation (D N : S) (s : Fin 2) := D * pderiv s N - N * pderiv s D

variable {x : Fin 2 → k} {a b : k × k}

theorem transverse (hd : det a b ≠ 0) :
    eval x (pderiv 0 (l b) * pderiv 1 (l a) - pderiv 0 (l a) * pderiv 1 (l b)) ≠ 0 := by
  have h : eval x (pderiv 0 (l b) * pderiv 1 (l a) - pderiv 0 (l a) * pderiv 1 (l b)) =
      -det a b := by
    simp [l, pderiv_X, det]
    ring
  rw [h]
  exact neg_ne_zero.mpr hd

theorem linear_cert {W D N : S} (hd : det a b ≠ 0) (ha : eval x (l a) = 0) (hw : eval x W ≠ 0)
    (hD : D = l a * l b * W) (hN : eval x N ≠ 0) :
    Cert (Ideal.span {equation D N 0, equation D N 1}) (Ideal.span {l a,l b}) x := by
  let A := fun s => -(N*W) * pderiv s (l b)
  let B := fun s => -(N*W) * pderiv s (l a) + l a * (W*pderiv s N - N*pderiv s W)
  have H (s) : equation D N s = A s * l a + B s * l b := by
    simp only [A,B,equation,hD,pderiv_mul]
    ring
  apply by_matrix (H 0) (H 1)
  have t := mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hN hw)) (transverse (x := x) hd)
  convert t using 1
  simp only [A,B,map_mul,map_sub,map_add,map_neg,ha]
  ring

theorem quadratic_cert {W D N A B : S} (hd : det a b ≠ 0)
    (ha : eval x (l a) = 0) (hb : eval x (l b) = 0) (hw : eval x W ≠ 0)
    (hD : D = l a * l b * W) (hN : N = l a * A + l b * B)
    (hA : eval x A ≠ 0) (hB : eval x B ≠ 0) :
    Cert (Ideal.span {equation D N 0, equation D N 1}) (Ideal.span {l a ^ 2,l b ^ 2}) x := by
  let U := fun s => -(A*W) * pderiv s (l b) + l b * (W*pderiv s A - A*pderiv s W)
  let V := fun s => -(B*W) * pderiv s (l a) + l a * (W*pderiv s B - B*pderiv s W)
  have H (s) : equation D N s = U s * l a ^ 2 + V s * l b ^ 2 := by
    simp only [U,V,equation,hD,hN,map_add,pderiv_mul]
    ring
  apply by_matrix (H 0) (H 1)
  have t := mul_ne_zero (mul_ne_zero (mul_ne_zero hA hB) (pow_ne_zero 2 hw))
    (transverse (x := x) hd)
  convert t using 1
  simp only [U,V,map_mul,map_sub,map_add,map_neg,ha,hb]
  ring

end RoundTwo.DNode
