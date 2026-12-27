import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # A rational parameter for all valid critical values of the lattice quadrilateral -/
noncomputable section
namespace RoundTwo.WElim

variable {K : Type*} [Field K] [CharZero K]

def relation (v : K) : Prop :=
  1024000*v^4 + 8294400*v^3 - 16956000*v^2 - 24485652*v - 1594323 = 0

omit [CharZero K] in
theorem substitute (A B v : K) (hA : A ≠ 0) (hl : A*v = B)
    (h : 1024000*B^4 + 8294400*B^3*A - 16956000*B^2*A^2 -
      24485652*B*A^3 - 1594323*A^4 = 0) : relation v := by
  rw [← hl] at h
  unfold relation
  apply mul_left_cancel₀ (pow_ne_zero 4 hA)
  linear_combination h

set_option maxHeartbeats 1200000 in
theorem eliminate (p q t v : K) (hw : p*(1-p) ≠ 0)
    (ht : t = 4+q-3*p) (hp : t*(2*p-1) = 9*(p*(1-p)))
    (hq : 3*(q*(1-q)) = t*(1-2*q))
    (hv : 80*v*(p*(1-p))*(q*(1-q)) = t^3) : relation v := by
  let d := 2*p-1
  let w := p*(1-p)
  let Q := 4-2*p-3*p^2
  let R := 3*p^2+4*p-5
  let U := R-Q
  have hd : t*d = 9*w := hp
  have hQ : q*d = Q := by
    dsimp [d,Q]
    linear_combination hp - (2*p-1)*ht
  have hR : (1-q)*d = R := by
    dsimp [d,R]
    dsimp [d,Q] at hQ
    linear_combination -hQ
  have hU : (1-2*q)*d = U := by
    dsimp [U]
    rw [← hR, ← hQ]
    ring
  have prod : Q*R = 3*w*U := by
    apply mul_left_cancel₀ (show (3:K) ≠ 0 by norm_num)
    calc
      _ = 3*(q*(1-q))*d^2 := by rw [← hQ, ← hR]; ring
      _ = (t*d)*((1-2*q)*d) := by rw [hq]; ring
      _ = _ := by rw [hd,hU]; ring
  have quartic : 9*p^4 - 18*p^3 - 26*p^2 + 53*p - 20 = 0 := by
    dsimp [U,Q,R,w] at prod
    linear_combination prod
  have hl : (80*d*U)*v = 243*w := by
    apply mul_left_cancel₀ (mul_ne_zero (show (3:K) ≠ 0 by norm_num) (pow_ne_zero 2 hw))
    change 3*w^2 * _ = 3*w^2 * _
    calc
      _ = 80*v*w*(3*w*U)*d := by ring
      _ = 80*v*(p*(1-p))*(q*(1-q))*d^3 := by
        rw [← prod, ← hQ, ← hR]
        dsimp [w]
        ring
      _ = (t*d)^3 := by rw [hv,mul_pow]
      _ = _ := by rw [hd]; ring
  have A : 80*d*U ≠ 0 := left_ne_zero_of_mul (hl.symm ▸
    (show (243:K)*w ≠ 0 from mul_ne_zero (by norm_num) hw) : (80*d*U)*v ≠ 0)
  refine substitute _ _ v A hl ?_
  dsimp [d,U,R,Q,w]
  linear_combination (-14693280768000 * (10240*p^8 + 1152*p^7 - 47600*p^6 + 23376*p^5 +
    56233*p^4 - 59250*p^3 + 12996*p^2 + 4131*p - 1458)) * quartic

end RoundTwo.WElim
