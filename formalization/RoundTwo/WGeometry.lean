import RoundTwo.WFan

/-! # Stationarity for W via the genuine interior area formula -/

noncomputable section
namespace RoundTwo.WGeometry
open PolarVolumes.Area

/- Differentiate the cleared identity in any direction. The area derivative
vanishes at an interior minimizer. -/
set_option maxHeartbeats 750000 in
theorem slope (z : Plane) (hz : z ∈ interior fan.body)
    (hm : IsMinOn fan.polarArea (interior fan.body) z) (v : Plane) :
    let x := z 0
    let y := z 1
    let a := y
    let b := 1-x+2*y
    let c := 5-x-2*y
    let d := 2*x-y
    let N := 5-x+8*y
    (-v 0 + 8*v 1)/N = v 1/a + (-v 0 + 2*v 1)/b +
      (-v 0 - 2*v 1)/c + (2*v 0 - v 1)/d := by
  intro x y a b c d N
  obtain ⟨ha,hb,hc,hd⟩ := (inside z).mp hz
  have hp : 0 < N := by
    change 0 < 5-z 0+8*z 1
    linarith
  have hcst : Continuous (fun t : ℝ => z + t • v) := by fun_prop
  let V := fan.polarArea z
  let P (t : ℝ) := z + t • v
  have g : HasDerivAt (fun t => fan.polarArea (P t)) 0 0 := by
    simpa only [Finset.sum_neg_distrib,fan.stationary z hz hm v,neg_zero] using fan.area_slope z v hz
  have f (i : Fin 2) : HasDerivAt (fun t => P t i) (v i) 0 := by
    simpa [P] using (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (z i))
  have sb := ((f 0).const_sub (1:ℝ)).add ((f 1).const_mul 2)
  have sc := ((f 0).const_sub (5:ℝ)).sub ((f 1).const_mul 2)
  have sd := ((f 0).const_mul 2).sub (f 1)
  have dn := ((f 0).const_sub (5:ℝ)).add ((f 1).const_mul 8)
  have h := (((g.mul (f 1)).mul sb).mul sc).mul sd
  have p0 : P 0 = z := by simp [P]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, p0, zero_mul, zero_add] at h
  let tN (t : ℝ) := 5 - P t 0 + 8 * P t 1
  have h' : HasDerivAt tN
      (((V*v 1*b + V*a*(-v 0+2*v 1))*c + V*a*b*(-v 0-2*v 1))*d +
        V*a*b*c*(2*v 0-v 1)) 0 := by
    apply h.congr_of_eventuallyEq
    filter_upwards [hcst.continuousAt.eventually (isOpen_interior.eventually_mem
      (by simpa using hz : z + (0:ℝ) • v ∈ interior fan.body))] with t ht
    exact (formula (P t) ht).symm
  have eq : -v 0 + 8*v 1 =
      ((V*v 1*b + V*a*(-v 0+2*v 1))*c + V*a*b*(-v 0-2*v 1))*d +
        V*a*b*c*(2*v 0-v 1) := dn.unique h'
  have ff : V*a*b*c*d = N := formula z hz
  have hv : V ≠ 0 := fun h0 => hp.ne' (by rw [← ff,h0]; ring)
  change 0 < a at ha
  change 0 < b at hb
  change 0 < c at hc
  change 0 < d at hd
  rw [eq,← ff]
  field_simp

theorem equations (z : Plane) (hz : z ∈ interior fan.body)
    (hm : IsMinOn fan.polarArea (interior fan.body) z) :
    let x := z 0
    let y := z 1
    let a := y
    let b := 1-x+2*y
    let c := 5-x-2*y
    let d := 2*x-y
    let N := 5-x+8*y
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < N ∧ fan.polarArea z * a*b*c*d = N ∧
    -1/N+1/b+1/c-2/d = 0 ∧ 8/N-1/a-2/b+2/c+1/d = 0 := by
  intro x y a b c d N
  obtain ⟨ha,hb,hc,hd⟩ := (inside z).mp hz
  refine ⟨ha,hb,hc,hd,?_,formula z hz,?_,?_⟩
  · change 0 < 5-z 0+8*z 1
    linarith
  · have hx := slope z hz hm ![1,0]
    norm_num at hx
    dsimp [N,b,c,d,x,y]
    rw [hx]
    ring
  · have hy := slope z hz hm ![0,1]
    norm_num at hy
    dsimp [N,a,b,c,d,x,y]
    rw [hy]
    ring

end RoundTwo.WGeometry
