import Results.LiftedAlgebra
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 4000000

namespace PolarVolumes.Lifted
open Filter Set
open scoped Topology
variable {K Q : Type} [TopologicalSpace K] {w : K → K → ℝ} {p : K → Q}

def rem (x : ℝ) := Real.log (1+x) - x
def slope (x : ℝ) := (1+x)⁻¹ - 1

theorem rem_path (x y t : ℝ) (h : |x+t*y| ≤ 1/2) :
    HasDerivAt (fun s => rem (x+s*y)) (slope (x+t*y)*y) t := by
  have hp : 0 < 1+(x+t*y) := by linarith [(abs_le.mp h).1]
  have hu : HasDerivAt (fun s => x+s*y) y t := by
    simpa using (((hasDerivAt_id' t).mul_const y).const_add x)
  simpa only [rem,slope,sub_mul,one_mul,div_eq_inv_mul, Pi.sub_def] using!
    ((hu.const_add 1).log hp.ne').sub hu

theorem slope_bound {x r : ℝ} (hx : |x| ≤ r) (hr : r ≤ 1/2) : |slope x| ≤ 2*r := by
  have hp : 1/2 ≤ 1+x := by linarith [(abs_le.mp hx).1]
  have hp' : 0 < 1+x := by linarith
  rw [show slope x = -x / (1+x) by unfold slope; field_simp; ring,
    abs_div,abs_neg,abs_of_pos hp',div_le_iff₀ hp']
  nlinarith [abs_nonneg x]

theorem slope_diff {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1/2)
    (b : ℝ) : |b*(slope x-slope y)| ≤ 4*|b*(x-y)| := by
  have hp : 1/2 ≤ 1+x := by linarith [(abs_le.mp hx).1]
  have hq : 1/2 ≤ 1+y := by linarith [(abs_le.mp hy).1]
  have hp' : 0 < 1+x := by linarith
  have hq' : 0 < 1+y := by linarith
  have hb : 1/4 ≤ (1+x)*(1+y) := by nlinarith
  have hz := mul_pos hp' hq'
  rw [show b*(slope x-slope y) = -(b*(x-y)) / ((1+x)*(1+y)) by
    unfold slope; field_simp; ring, abs_div,abs_neg,abs_of_pos hz,div_le_iff₀ hz]
  nlinarith [abs_nonneg (b*(x-y))]

theorem slope_apply {r : ℝ} (u v : X0 w p) (hu : ‖u‖ ≤ r) (hr : r ≤ 1/2)
    (x y : K) :
    |w x y * (slope (val u x) * val v x - slope (val u y) * val v y)| ≤
      6*r*‖v‖ := by
  have hx := (val_le u x).trans hu
  have hy := (val_le u y).trans hu
  have hh := (slope_diff hx hy hr (w x y)).trans
    (mul_le_mul_of_nonneg_left ((del_le u x y).trans hu) (by norm_num))
  rw [show w x y * (slope (val u x) * val v x - slope (val u y) * val v y) =
    w x y * (slope (val u x) - slope (val u y)) * val v x +
    slope (val u y) * (w x y * (val v x-val v y)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (slope _)]
  have hr0 := (norm_nonneg u).trans hu
  exact (add_le_add (mul_le_mul hh (val_le v x) (abs_nonneg _) (by positivity))
    (mul_le_mul (slope_bound hy hr) (del_le v x y) (abs_nonneg _) (by positivity))).trans
    (by linarith)

theorem norm_interp {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u v : X} {r s : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖v + s • (u-v)‖ ≤ r := by
  rw [show v + s • (u-v) = (1-s) • v + s • u by
    rw [smul_sub,sub_smul,one_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,
    abs_of_nonneg (sub_nonneg.mpr hs.2)]
  nlinarith [hs.1,hs.2]

theorem segment_bound {r : ℝ} {u v : X0 w p} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    (hr : r ≤ 1/2) :
    let R := fun x => rem (val u x) - rem (val v x)
    (∀ x, |R x| ≤ 6*r*‖u-v‖) ∧
    ∀ x y, |w x y * (R x - R y)| ≤ 6*r*‖u-v‖ := by
  let d := u-v
  let z (s : ℝ) := v + s • d
  have hz (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : ‖z s‖ ≤ r := by
    exact norm_interp hu hv hs
  let f (x : K) (s : ℝ) := rem (val v x + s * val d x)
  let g (x : K) (s : ℝ) := slope (val (z s) x) * val d x
  have df (x : K) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt (f x) (g x s) s :=
    rem_path (val v x) (val d x) s (((val_le (z s) x).trans (hz s hs)).trans hr)
  have h1 (x : K) : f x 1 = rem (val u x) := by
    change rem (val v x + 1 * (val u x - val v x)) = _
    ring_nf
  have h0 (x : K) : f x 0 = rem (val v x) := by simp [f]
  dsimp only
  constructor
  · intro x
    rw [← h1,← h0,← Real.norm_eq_abs]
    apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := g x)
      (fun s hs => (df x s hs).hasDerivWithinAt)
    intro s hs
    have he := (val_le (z s) x).trans (hz s (Ico_subset_Icc_self hs))
    have hr0 := (norm_nonneg u).trans hu
    unfold g
    rw [Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul (slope_bound he hr) (val_le d x) (abs_nonneg _) (by positivity)).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg d)
  · intro x y
    have hi := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f:=fun s => w x y * (f x s - f y s)) (f':=fun s => w x y * (g x s - g y s))
      (C:=6*r*‖d‖)
      (fun s hs => (((df x s hs).sub (df y s hs)).const_mul (w x y)).hasDerivWithinAt)
      (fun s hs => slope_apply (z s) d (hz s (Ico_subset_Icc_self hs)) hr x y)
    rw [h1,h1,h0,h0,Real.norm_eq_abs,← mul_sub,sub_sub_sub_comm] at hi
    exact hi


variable [DiscreteTopology K]

def residual (u : X0 w p) : X0 w p := by
  classical
  by_cases h : ‖u‖ ≤ 1/2
  · have hh := segment_bound h (u:=u) (v:=0) (by simp) le_rfl
    exact bundle w p _ _ hh.1 hh.2 (fun x y e => by
      change rem (val u x) - rem 0 = rem (val u y) - rem 0
      rw [show val u x = val u y from u.property x y e])
  · exact 0

theorem residual_val {u : X0 w p} (h : ‖u‖ ≤ 1/2) (x : K) :
    val (residual u) x = rem (val u x) := by
  unfold residual
  rw [dif_pos h]
  change rem (val u x) - rem 0 = _
  simp [rem]

theorem residual_lip {u v : X0 w p} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hr : r ≤ 1/2) :
    ‖residual u - residual v‖ ≤ 6*r*‖u-v‖ := by
  have he (x : K) : val (residual u - residual v) x = rem (val u x) - rem (val v x) :=
    congrArg₂ (· - ·) (residual_val (hu.trans hr) x) (residual_val (hv.trans hr) x)
  obtain ⟨ha,hb⟩ := segment_bound hu hv hr
  have hr0 := (norm_nonneg u).trans hu
  apply xle _ (by positivity)
  · intro x; rw [he]; exact ha x
  · intro x y; rw [he,he]; exact hb x y

def logOne (u : X0 w p) := u + residual u

theorem logOne_val {u : X0 w p} (h : ‖u‖ ≤ 1/2) (x : K) :
    0 < 1 + val u x ∧ val (logOne u) x = Real.log (1 + val u x) := by
  refine ⟨by linarith [(abs_le.mp ((val_le u x).trans h)).1],?_⟩
  change val u x + val (residual u) x = _
  rw [residual_val h,rem]
  ring

theorem strict_rem {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → X)
    (h : ∀ {u v : X} {r : ℝ}, ‖u‖ ≤ r → ‖v‖ ≤ r → r ≤ 1/2 →
      ‖f u - f v‖ ≤ 6*r*‖u-v‖) :
    HasStrictFDerivAt (fun u => u + f u) (ContinuousLinearMap.id ℝ X) 0 := by
  apply hasStrictFDerivAt_iff_isLittleO.mpr
  apply Asymptotics.isLittleO_iff.mpr
  intro c hc
  let r := min (1/2 : ℝ) (c/6)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [Metric.ball_mem_nhds ((0:X), (0:X)) hr] with a ha
  rw [Metric.mem_ball, Prod.dist_eq,dist_zero_right,dist_zero_right,max_lt_iff] at ha
  change ‖(a.1 + f a.1) - (a.2 + f a.2) - (a.1-a.2)‖ ≤ c*‖a.1-a.2‖
  rw [add_sub_add_comm,add_sub_cancel_left]
  exact (h ha.1.le ha.2.le (min_le_left _ _)).trans
    (mul_le_mul_of_nonneg_right (by linarith [show r ≤ c/6 from min_le_right _ _]) (norm_nonneg _))

theorem logOne_strict : HasStrictFDerivAt (logOne (w:=w) (p:=p))
    (ContinuousLinearMap.id ℝ (X0 w p)) 0 :=
  strict_rem (X:=X0 w p) residual (fun hu hv hr => residual_lip hu hv hr)

#print axioms logOne_strict
#print axioms logOne_val
end PolarVolumes.Lifted

