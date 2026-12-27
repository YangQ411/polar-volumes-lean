import RoundTwo.WElim

/-! # From the two logarithmic derivatives in the original affine chart -/
noncomputable section
namespace RoundTwo.WElim

variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 3000000 in
theorem affine (x y v : K) :
    let a := y
    let b := 1-x+2*y
    let c := 5-x-2*y
    let d := 2*x-y
    let N := 5-x+8*y
    a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → N ≠ 0 →
    v*a*b*c*d = N → -1/N+1/b+1/c-2/d = 0 →
    8/N-1/a-2/b+2/c+1/d = 0 → relation v := by
  intro a b c d N ha hb hc hd hN hv hX hY
  let p := 10*a/N
  let q := 2*d/N
  let t := 20/N
  have pc : 1-p = c/N := by
    dsimp [p]
    field_simp
    dsimp [c,N,a]
    ring
  have qb : 1-q = 5*b/N := by
    dsimp [q]
    field_simp
    dsimp [b,N,d]
    ring
  have hw : p*(1-p) ≠ 0 := by
    rw [pc]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) ha) hN) (div_ne_zero hc hN)
  refine eliminate p q t v hw ?_ ?_ ?_ ?_
  · dsimp [p,q,t]
    field_simp
    dsimp [a,d,N]
    ring
  · have he : t*(2*p-1)-9*(p*(1-p)) =
        10*a*c/N^2 * ((1+3*x)*(-1/N+1/b+1/c-2/d) +
                       (2+3*y)*(8/N-1/a-2/b+2/c+1/d)) := by
      rw [pc]
      dsimp [t,p]
      field_simp
      dsimp [a,b,c,d,N]
      ring
    rw [hX,hY] at he
    linear_combination he
  · have he : 3*(q*(1-q))-t*(1-2*q) =
        10*b*d/N^2 * ((5-x)*(-1/N+1/b+1/c-2/d) -
                       y*(8/N-1/a-2/b+2/c+1/d)) := by
      rw [qb]
      dsimp [t,q]
      field_simp
      dsimp [a,b,c,d,N]
      ring
    rw [hX,hY] at he
    linear_combination he
  · rw [pc,qb]
    dsimp [t,p,q]
    field_simp
    linear_combination 8000 * hv

end RoundTwo.WElim
