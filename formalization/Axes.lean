import Factor

noncomputable section
open Set P4 Filter Topology
open scoped ContDiff
namespace P5

/-- A skew form on the coordinate plane. The sign uses dμ(u) = ω(u,X). -/
theorem plane_pair (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (skew : ∀ x y, B x y = - B y x) (x z : ℂ) :
    B z (Complex.I * x) = B 1 Complex.I * (x.re * z.re + x.im * z.im) := by
  have diag (a : ℂ) : B a a = 0 := by linarith [skew a a]
  have split (a : ℂ) : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    simp [Complex.re_add_im]
  have e : Complex.I * x = (-x.im) • (1 : ℂ) + x.re • Complex.I := by
    simpa only [Complex.I_mul_re,Complex.I_mul_im] using split (Complex.I * x)
  calc
    _ = B (z.re • (1:ℂ) + z.im • Complex.I) ((-x.im) • (1 : ℂ) + x.re • Complex.I) :=
      congrArg₂ (fun a b => B a b) (split z) e
    _ = _ := by
      simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply,smul_eq_mul,diag,skew Complex.I 1]
      ring

/-- Data on a transverse disk in a linearizing chart. B is the restriction
of the pulled-back two-form to the indicated real coordinate plane.
alpha is the Liouville form restricted to vectors of that plane. -/
structure Plane (i : Bool) (R : ℝ) (m : D → ℝ) where
  B : D → ℂ →L[ℝ] ℂ →L[ℝ] ℝ
  alpha : D → ℂ →L[ℝ] ℝ
  smooth : ContDiffOn ℝ ∞ B (Metric.ball P4.center R)
  skew : ∀ v ∈ Metric.ball P4.center R, ∀ z w, B v z w = - B v w z
  pos : 0 < B P4.center 1 Complex.I
  dm : DifferentiableOn ℝ m (Metric.ball P4.center R)
  potential : ∀ v ∈ Metric.ball P4.center R, m v = alpha v (Complex.I * axis i v)
  hamilton : ∀ v ∈ Metric.ball P4.center R, ∀ z : ℂ,
    fderiv ℝ m v (insert i z) = B v z (Complex.I * axis i v)

theorem normalize {i : Bool} {R : ℝ} (hR : 0 < R) {m : D → ℝ} (d : Plane i R m) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ c : D → ℝ,
      ContDiffOn ℝ ∞ c (Metric.ball P4.center r) ∧
      (∀ v ∈ Metric.ball P4.center r, 0 < c v) ∧
      (∀ v ∈ Metric.ball P4.center r, m v = (‖axis i v‖^2/2) * c v) := by
  let b : D → ℝ := fun v => d.B v 1 Complex.I
  have hb : ContDiffOn ℝ ∞ b (Metric.ball P4.center R) :=
    (d.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have n : ∀ᶠ v in 𝓝 P4.center, 0 < b v :=
    (hb.continuousOn.continuousAt (Metric.ball_mem_nhds _ hR)).eventually
      (lt_mem_nhds d.pos)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp n
  have sm := Metric.ball_subset_ball (x := P4.center) (min_le_left R r)
  have hs := hb.mono sm
  have pos : ∀ v ∈ Metric.ball P4.center (min R r), 0 < b v :=
    fun v hv => sub (Metric.ball_subset_ball (min_le_right R r) hv)
  have h := factor_eq i hs pos (d.dm.mono sm) (fun v hv hz => by
    rw [d.potential v (sm hv),hz,mul_zero,map_zero]) (fun v hv z =>
      (d.hamilton v (sm hv) z).trans (plane_pair _ (d.skew v (sm hv)) _ _))
  exact ⟨_,lt_min hR hr,min_le_left _ _,_,factor_smooth i hs,fun v hv => (h v hv).1,
    fun v hv => (h v hv).2.trans (mul_comm _ _)⟩

#check normalize
#print axioms normalize
#check plane_pair
#print axioms plane_pair
end P5
