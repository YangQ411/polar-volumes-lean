import TubeLink
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Axes

open Set MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Geo.Single
abbrev D := (Fin 2 → ℝ) × ℂ
def axis (v : D) := v.2
def insert (z : ℂ) : D := (0,z)
def path (v : D) (t : ℝ) : D := (v.1,t • v.2)
def factor (b : D → ℝ) (v : D) : ℝ :=
  2 * ∫ t in (0:ℝ)..1, t * b (path v t)

theorem path_mem {v : D} {r : ℝ} (hv : v ∈ Metric.ball 0 r)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : path v t ∈ Metric.ball 0 r := by
  simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def,max_lt_iff] at hv ⊢
  have mul (z : ℂ) (hz : ‖z‖ < r) : ‖t • z‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
  exact ⟨hv.1,mul _ hv.2⟩

theorem factor_smooth {r : ℝ} {b : D → ℝ}
    (hb : ContDiffOn ℝ ∞ b (Metric.ball 0 r)) :
    ContDiffOn ℝ ∞ (factor b) (Metric.ball 0 r) := by
  let F := fun (v : D) (t : ℝ) => t * b (path v t)
  have hd : ContDiff ℝ ∞ (fun p : D × ℝ => path p.1 p.2) := by
    unfold path; fun_prop
  have h : ContDiffOn ℝ ∞ F.uncurry (Metric.ball 0 r ×ˢ uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact contDiffOn_snd.mul (hb.comp hd.contDiffOn fun _ hx => path_mem hx.1 hx.2)
  exact contDiffOn_const.mul (h.parametric_intervalIntegral Metric.isOpen_ball)

theorem path_deriv (v : D) (t : ℝ) :
    HasDerivAt (path v) (insert (axis v)) t := by
  have hd (z : ℂ) : HasDerivAt (fun s : ℝ => s • z) z t := by
    simpa using (hasDerivAt_id' t).smul_const z
  exact (hasDerivAt_const t v.1).prodMk (hd v.2)

theorem factor_eq {r : ℝ} {b m : D → ℝ}
    (hb : ContDiffOn ℝ ∞ b (Metric.ball 0 r))
    (pos : ∀ v ∈ Metric.ball 0 r, 0 < b v)
    (dm : DifferentiableOn ℝ m (Metric.ball 0 r))
    (zero : ∀ v ∈ Metric.ball 0 r, axis v = 0 → m v = 0)
    (ham : ∀ v ∈ Metric.ball 0 r, ∀ z : ℂ,
       fderiv ℝ m v (insert z) = b v * ((axis v).re * z.re + (axis v).im * z.im))
    (v : D) (hv : v ∈ Metric.ball 0 r) :
    0 < factor b v ∧ m v = factor b v * (‖axis v‖^2 / 2) := by
  let g := fun t : ℝ => t * b (path v t)
  have cg : ContinuousOn g (Icc (0:ℝ) 1) := continuousOn_id.mul
    (hb.continuousOn.comp (fun t _ => (path_deriv v t).continuousAt.continuousWithinAt)
      (fun _ ht => path_mem hv ht))
  have pg : 0 < ∫ t in (0:ℝ)..1, g t := by
    apply intervalIntegral.integral_pos zero_lt_one cg
    · exact fun t ht => mul_nonneg ht.1.le (pos _ (path_mem hv ⟨ht.1.le,ht.2⟩)).le
    · exact ⟨1,⟨zero_le_one,le_rfl⟩,mul_pos zero_lt_one
        (pos _ (path_mem hv ⟨zero_le_one,le_rfl⟩))⟩
  let q := ‖axis v‖^2
  have deriv (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => m (path v s)) (g t * q) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h := path_mem hv ht
    have da := dm.differentiableAt (Metric.isOpen_ball.mem_nhds h)
    have e : g t * q = fderiv ℝ m (path v t) (insert (axis v)) := by
      rw [ham _ h, show axis (path v t) = t • axis v by rfl]
      simp only [g,q,Complex.sq_norm,Complex.normSq_apply,Complex.smul_re,
        Complex.smul_im,smul_eq_mul]
      ring
    rw [e]
    exact da.hasFDerivAt.comp_hasDerivAt t (path_deriv v t)
  have integ : IntervalIntegrable (fun t => g t * q) volume 0 1 :=
    (cg.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt deriv integ
  have z := zero _ (path_mem hv (left_mem_Icc.mpr zero_le_one))
    (by simp [path,axis])
  rw [intervalIntegral.integral_mul_const, z, sub_zero,
    show path v 1 = v by simp [path]] at eq
  refine ⟨mul_pos two_pos pg,?_⟩
  change m v = 2 * (∫ t in (0:ℝ)..1, g t) * (q/2)
  rw [← eq];ring

structure Plane (R : ℝ) (m : D → ℝ) where
  B : D → ℂ →L[ℝ] ℂ →L[ℝ] ℝ
  alpha : D → ℂ →L[ℝ] ℝ
  smooth : ContDiffOn ℝ ∞ B (Metric.ball 0 R)
  skew : ∀ v ∈ Metric.ball 0 R, ∀ z w, B v z w = - B v w z
  pos : 0 < B 0 1 Complex.I
  dm : DifferentiableOn ℝ m (Metric.ball 0 R)
  potential : ∀ v ∈ Metric.ball 0 R, m v = alpha v (Complex.I * axis v)
  hamilton : ∀ v ∈ Metric.ball 0 R, ∀ z : ℂ,
    fderiv ℝ m v (insert z) = B v z (Complex.I * axis v)

theorem normalize {R : ℝ} (hR : 0 < R) {m : D → ℝ} (d : Plane R m) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∃ c : D → ℝ,
      ContDiffOn ℝ ∞ c (Metric.ball 0 r) ∧
      (∀ v ∈ Metric.ball 0 r, 0 < c v) ∧
      (∀ v ∈ Metric.ball 0 r, m v = (‖axis v‖^2/2) * c v) := by
  let b : D → ℝ := fun v => d.B v 1 Complex.I
  have hb : ContDiffOn ℝ ∞ b (Metric.ball 0 R) :=
    (d.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  have n : ∀ᶠ v in 𝓝 0, 0 < b v :=
    (hb.continuousOn.continuousAt (Metric.ball_mem_nhds _ hR)).eventually
      (lt_mem_nhds d.pos)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp n
  have sm := Metric.ball_subset_ball (x := (0:D)) (min_le_left R r)
  have hs := hb.mono sm
  have pos : ∀ v ∈ Metric.ball 0 (min R r), 0 < b v :=
    fun v hv => sub (Metric.ball_subset_ball (min_le_right R r) hv)
  have h := factor_eq hs pos (d.dm.mono sm) (fun v hv hz => by
    rw [d.potential v (sm hv),hz,mul_zero,map_zero]) (fun v hv z =>
      (d.hamilton v (sm hv) z).trans (P5.plane_pair _ (d.skew v (sm hv)) _ _))
  exact ⟨_,lt_min hR hr,min_le_left _ _,_,factor_smooth hs,fun v hv => (h v hv).1,
    fun v hv => (h v hv).2.trans (mul_comm _ _)⟩


end Geo.Single
#print axioms Geo.Single.normalize
