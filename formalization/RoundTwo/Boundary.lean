import RoundTwo.BoundaryMoving
import RoundTwo.BoundaryChart

/-! # Boundary classification for the independent parameter family -/

noncomputable section
namespace RoundTwo.Boundary
open MvPolynomial Gen

variable {n : ℕ} {k : Type} [Field k] [CharZero k] [Algebra (K n) k]

theorem lifted_general (n : ℕ) (k : Type) [Field k] [Algebra (K n) k] :
    General (liftRows n k) :=
  map_general _ (generic_general n) (algebraMap (K n) k)

theorem infinity [Algebra.IsSeparable (K n) k] (x : Fin 3 → k)
    (hz : x 2 = 0) (hx : aeval x (Fh (rows n) 0) = 0) (hy : aeval x (Fh (rows n) 1) = 0) :
    x = 0 := by
  let a := liftRows n k
  rw [eval_Fh] at hx hy
  by_cases hd : eval x (Cyclic.Dh a) = 0
  · obtain ⟨i,j,hij,hi,hj⟩ := (poles_iff a x (lifted_general n k)).mp ⟨hd,hx,hy⟩
    exact infinity_two a x (lifted_general n k) hz i j hij hi hj
  by_cases he : x 0 ≠ 0 ∨ x 1 ≠ 0
  · have hn := no_singular x (.inl hz) he hd hx hy
    have e := congrArg (eval x) (euler a)
    simp only [a,map_add,map_mul,eval_X,hz,zero_mul,hx,hy,mul_zero,zero_add,map_neg,map_ofNat] at e
    exact (mul_ne_zero (mul_ne_zero (by norm_num : -(3 : k) ≠ 0) hn) hd e.symm).elim
  push Not at he
  funext i
  fin_cases i
  · exact he.1
  · exact he.2
  · exact hz

theorem singular [Algebra.IsSeparable (K n) k] (x : Fin 2 → k)
    (hd : aeval x (D (rows n)) ≠ 0)
    (hx : aeval x (F (rows n) 0) = 0) (hy : aeval x (F (rows n) 1) = 0) :
    aeval x (N (rows n)) ≠ 0 := by
  rw [eval_N]
  rw [eval_F] at hx hy
  rw [eval_D] at hd
  by_cases he : x 0 ≠ 0 ∨ x 1 ≠ 0
  · exact no_singular (affine x) (.inr rfl) he hd hx hy
  push Not at he
  exact origin_ne (affine x) he.1 he.2 rfl

theorem poles (x : Fin 2 → k) :
    (aeval x (D (rows n)) = 0 ∧ aeval x (F (rows n) 0) = 0 ∧ aeval x (F (rows n) 1) = 0) ↔
    ∃ i j, i ≠ j ∧ aeval x (Cyclic.l (rows n i)) = 0 ∧ aeval x (Cyclic.l (rows n j)) = 0 := by
  simp only [eval_D,eval_F,eval_l]
  exact poles_iff _ (affine x) (lifted_general n k)

/-- Over the algebraic closure of the full independent parameter field there is no
intersection at infinity. Off the poles no critical point has zero numerator.
The pole solutions are exactly the pairwise crossings. -/
theorem R6a_BOUNDARY (n : ℕ) : Gen.Boundary (rows n) :=
  ⟨generic_general n, infinity, singular, poles⟩

end RoundTwo.Boundary
