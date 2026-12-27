import Results.RealSolution
import Results.CanonicalRicci
import Results.AnalyticChartStrata
import Results.ConeHessian

noncomputable section
namespace PolarVolumes.Analytic
open Set Filter
open scoped Classical ContDiff Topology ComplexConjugate ComplexOrder
open ConeHessian

namespace Levi

def logReal (w : W) : Space := fun k => (w k).re

theorem real_shift (w u : W) (t : ℝ) :
    logReal (w + t • u) = logReal w + t • logReal u := by
  ext i
  simp [logReal]

theorem real_unit (i : Fin 3) : logReal (unit i) = axis i := by
  ext j
  simp [unit,logReal,axis,Pi.single_apply,eq_comm]
  split <;> simp

theorem imag_unit (i : Fin 3) : logReal (Complex.I • unit i) = 0 := by
  ext j
  simp [unit,logReal,Pi.single_apply]
  split <;> simp

theorem directional {f : W → ℝ} {z : W} (hf : DifferentiableAt ℝ f z) (v : W) :
    fderiv ℝ f z v = deriv (fun t : ℝ => f (z + t • v)) 0 := by
  have h : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)).deriv.symm

theorem real_mixed {f : Space → ℝ} {z : W} (hf : ContDiffAt ℝ 2 (f ∘ logReal) z)
    (u v : W) : H (f ∘ logReal) z u v =
      direct (direct f (logReal v)) (logReal u) (logReal z) := by
  have h₁ := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  rw [H_apply hf,directional (h₁.clm_apply (differentiableAt_const v)),direct]
  apply Filter.EventuallyEq.deriv_eq
  have hc : Tendsto (fun t : ℝ => z + t • u) (𝓝 0) (𝓝 z) :=
    by simpa using (show ContinuousAt (fun t : ℝ => z + t • u) 0 by fun_prop).tendsto
  filter_upwards [hc.eventually (hf.eventually (by simp))] with t ht
  rw [directional (ht.differentiableAt (by norm_num))]
  simp only [Function.comp_apply,real_shift,direct]

theorem real_entry {f : Space → ℝ} {z : W} (hf : ContDiffAt ℝ 2 (f ∘ logReal) z)
    (i j : Fin 3) :
    form (f ∘ logReal) z (unit i) (unit j) = (hessian f (logReal z) j i : ℂ) / 4 := by
  have hd (g : Space → ℝ) (x : Space) : direct g 0 x = 0 := by simp [direct]
  simp only [form,L,real_mixed hf,real_unit,imag_unit,hd,smul_smul,Complex.I_mul_I,
    neg_one_smul]
  simp [hessian,direct]

end Levi

def uniformize (w : W) : W := fun k => Complex.exp (w k / 2)

theorem uniformize_torus (w : W) : uniformize w ∈ torus :=
  fun _ => Complex.exp_ne_zero _

theorem uniformize_surj {t : W} (ht : t ∈ torus) : ∃ w, uniformize w = t := by
  refine ⟨fun k => Complex.log (t k) * 2,?_⟩
  ext k
  simp [uniformize,Complex.exp_log (ht k)]

theorem uniformize_shift (w : W) (i : Fin 3) (t : ℂ) :
    uniformize (w + t • ((2:ℂ) • Levi.unit i)) = unitCurve i t * uniformize w := by
  funext k
  by_cases h : i = k
  · subst k
    simp [uniformize,Levi.unit,unitCurve,← Complex.exp_add]
    ring_nf
  simp [uniformize,Levi.unit,unitCurve,h,Ne.symm h]

namespace Patch
open PentagonToric (Vec)
open Levi
variable {ι : Type} {v : ι → Vec} (P : Patch v)

def expo (w : W) := P.diagonal (uniformize w) 1

theorem expo_torus (w : W) : P.expo w ∈ torus := by
  intro i
  exact mul_ne_zero (χ_ne (uniformize_torus w) _) one_ne_zero

theorem expo_onto {z : W} (hz : z ∈ torus) : ∃ w, P.expo w = z := by
  obtain ⟨w,hw⟩ := uniformize_surj (P.param_ne hz)
  refine ⟨w,?_⟩
  funext i
  rw [expo,diagonal,hw,P.param_weights hz,Pi.one_apply,mul_one]

theorem expo_analytic (w : W) : AnalyticAt ℂ P.expo w := by
  have he (k : Fin 3) : AnalyticAt ℂ (fun y => uniformize y k) w :=
    (((ContinuousLinearMap.proj k : W →L[ℂ] ℂ).analyticAt w).div
      analyticAt_const (by norm_num : (2:ℂ) ≠ 0)).cexp
  have ht := uniformize_torus w
  apply AnalyticAt.pi (f := fun (i : Fin 3) (y : W) => P.expo y i)
  intro i
  exact ((((he 0).zpow (ht 0)).mul (he 1 |>.zpow (ht 1))).mul ((he 2).zpow (ht 2))).mul analyticAt_const

theorem expo_deriv (w : W) (i : Fin 3) :
    fderiv ℂ P.expo w ((2:ℂ) • unit i) = P.frame (P.expo w) i := by
  have h : HasDerivAt (fun t : ℂ => w + t • ((2:ℂ) • unit i)) ((2:ℂ) • unit i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).smul_const ((2:ℂ) • unit i)).const_add w)
  have hd := (P.expo_analytic w).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 h (by simp)
  have he : (P.expo ∘ fun t : ℂ => w + t • ((2:ℂ) • unit i)) =
      fun t => P.diagonal (unitCurve i t) (P.expo w) := by
    funext t k
    simp only [Function.comp_apply,expo,uniformize_shift,diagonal,χ_mul,mul_assoc]
  rw [he] at hd
  exact hd.unique (P.frame_derivative _ _)

theorem expo_jac (w : W) :
    (fderiv ℂ P.expo w).det * 8 = P.expo w 0 * P.expo w 1 * P.expo w 2 := by
  have e := det_columns (fderiv ℂ P.expo w) (fun i => (2:ℂ) • unit i)
  simp_rw [P.expo_deriv w] at e
  have h : (Matrix.of fun i j : Fin 3 => ((2:ℂ) • unit j) i).det = 8 := by
    norm_num [Matrix.det_fin_three,unit,Pi.single_apply]
  rw [h,P.frame_det] at e
  exact e.symm

theorem expo_height (w : W) :
    P.expo w 0 * P.expo w 1 = uniformize w 2 := by
  simp only [expo,diagonal,Pi.one_apply,mul_one]
  exact P.height_weight (uniformize_torus w)

theorem uniformize_squared (w : W) :
    uniformize w 2 * conj (uniformize w 2) = (Real.exp (logReal w 2) : ℂ) := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [uniformize,Complex.norm_exp,Complex.div_ofNat_re,Levi.logReal]
  rw [sq,← Real.exp_add,add_halves]

theorem real_det (f : Space → ℝ) (w : W) (hf : ContDiffAt ℝ 2 (f ∘ logReal) w) :
    (matrix (f ∘ logReal) w).det * 64 = ((hessian f (logReal w)).det : ℂ) := by
  have h (i j : Fin 3) : matrix (f ∘ logReal) w i j = (hessian f (logReal w) j i : ℂ) / 4 :=
    real_entry hf i j
  simp only [Matrix.det_fin_three,h]
  push_cast
  ring

theorem density_pullback {F : W → ℝ} {f : Space → ℝ} (w : W)
    (hf : ContDiffAt ℝ 2 F (P.expo w)) (he : F ∘ P.expo = f ∘ logReal) :
    density F (P.expo w) * (Real.exp (logReal w 2) : ℂ) =
      ((hessian f (logReal w)).det : ℂ) := by
  have h' : ContDiffAt ℝ 2 (f ∘ logReal) w := by
    rw [← he]
    exact hf.comp w ((P.expo_analytic w).contDiffAt.restrict_scalars ℝ)
  have hd := real_det f w h'
  rw [← he,det_comp (P.expo_analytic w) hf] at hd
  have hj := P.expo_jac w
  rw [P.expo_height] at hj
  rw [← hd,density,← uniformize_squared]
  calc
    _ = (matrix F (P.expo w)).det * ((uniformize w 2 * P.expo w 2) *
        conj (uniformize w 2 * P.expo w 2)) := by rw [map_mul];ring
    _ = _ := by rw [← hj,map_mul,map_ofNat]; ring

theorem matrix_pos {F : W → ℝ} {z : W} (hf : ContDiffAt ℝ 2 F z)
    (hp : ∀ u : W, u ≠ 0 → 0 < L F z u u) : (matrix F z).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    exact (hermitian hf (unit i) (unit j)).symm
  intro u hu
  have he : star u ⬝ᵥ (matrix F z).mulVec u = form F z u u := by
    rw [expansion_left hf,dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [expansion,Matrix.mulVec,dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [he,Complex.pos_iff]
  constructor
  · simpa [form] using hp u hu
  have h := congrArg Complex.im (hermitian hf u u)
  rw [Complex.conj_im] at h
  linarith

theorem re_im (u : W) (hu : u ≠ 0) :
    logReal u ≠ 0 ∨ logReal (Complex.I • u) ≠ 0 := by
  by_contra! hn
  apply hu
  funext i
  have h := congrFun hn.2 i
  apply Complex.ext
  · exact congrFun hn.1 i
  simpa [Levi.logReal] using h

theorem real_pos {f : Space → ℝ} {w : W} (hf : ContDiffAt ℝ 2 (f ∘ logReal) w)
    (hp : ∀ h : Space, h ≠ 0 → 0 < direct (direct f h) h (logReal w))
    (u : W) (hu : u ≠ 0) : 0 < L (f ∘ logReal) w u u := by
  have hnn (h : Space) : 0 ≤ direct (direct f h) h (logReal w) := by
    by_cases hz : h = 0
    · simp [hz,direct]
    exact (hp _ hz).le
  rw [L,real_mixed hf,real_mixed hf]
  apply div_pos _ (by norm_num)
  rcases re_im _ hu with h | h
  · exact add_pos_of_pos_of_nonneg (hp _ h) (hnn _)
  exact add_pos_of_nonneg_of_pos (hnn _) (hp _ h)

theorem positive_pullback {F : W → ℝ} {f : Space → ℝ} (w : W)
    (hf : ContDiffAt ℝ 2 F (P.expo w)) (he : F ∘ P.expo = f ∘ logReal)
    (hp : ∀ h : Space, h ≠ 0 → 0 < direct (direct f h) h (logReal w)) :
    (matrix F (P.expo w)).PosDef := by
  have h' : ContDiffAt ℝ 2 (f ∘ logReal) w := by
    rw [← he]
    exact hf.comp w ((P.expo_analytic w).contDiffAt.restrict_scalars ℝ)
  have hj : (fderiv ℂ P.expo w).det ≠ 0 :=
    left_ne_zero_of_mul ((P.expo_jac w).trans_ne (mul_ne_zero
      (mul_ne_zero (P.expo_torus w 0) (P.expo_torus w 1)) (P.expo_torus w 2)))
  have hs : Function.Surjective (fderiv ℂ P.expo w) :=
    (LinearMap.equivOfDetNeZero (fderiv ℂ P.expo w).toLinearMap hj).surjective
  apply matrix_pos hf
  intro u hu
  obtain ⟨x,rfl⟩ := hs u
  have hn : x ≠ 0 := fun e => hu (by rw [e,map_zero])
  rw [← L_comp (P.expo_analytic w) hf,he]
  exact real_pos h' hp x hn

open Area Transverse Moment
variable [Fintype ι] {U : Set Plane}

theorem expo_character (w : W) (a : Toric.lattice v) :
    (P.write (P.expo w)).val a = χ (uniformize w) a.val := by
  have h : (1:W) ∈ cylinder := one_ne_zero
  rw [expo,P.write_diagonal (uniformize_torus w) h]
  change χ (uniformize w) a.val * (P.write 1).val a = _
  simp [P.write_val 1 h,monomial,coeff]

/-- Local consequence for every chart, conditional on a real solution and
a C² extension of its specified potential on the dense complex torus. -/
theorem transfer (S : Solution U) (b : Plane) (Φ : target v → ℝ)
    (he : ∀ w : W, ∀ y : target v, (∀ a, y.val a = χ (uniformize w) a.val) →
      Φ y = cone b S.potential (logReal w))
    (hs : ∀ z ∈ cylinder, ContDiffAt ℝ 2 (Φ ∘ P.write) z)
    (z : W) (hz : z ∈ cylinder) :
    density (Φ ∘ P.write) z = 1 ∧
    (matrix (Φ ∘ P.write) z).PosDef ∧
    ∀ u v, ricci (Φ ∘ P.write) z u v = 0 := by
  let F := Φ ∘ P.write
  have he' : F ∘ P.expo = cone b S.potential ∘ logReal := by
    funext w
    exact he w _ (P.expo_character w)
  have hs' (w : W) : ContDiffAt ℝ 2 F (P.expo w) := hs _ (P.expo_torus w 2)
  have hd (y : W) (hy : y ∈ torus) : density F y = ((1 : ℝ) : ℂ) := by
    obtain ⟨w,rfl⟩ := P.expo_onto hy
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos (logReal w 2)).ne')
    rw [P.density_pullback w (hs' w) he',S.cone_density,Complex.ofReal_one,one_mul]
  have hp (y : W) (hy : y ∈ torus) : (matrix F y).PosDef := by
    obtain ⟨w,rfl⟩ := P.expo_onto hy
    exact P.positive_pullback w (hs' w) he'
      (fun h hn => positive_mixed S.second_scaled S.positive_scaled b h _ hn)
  exact ⟨(extend_density (hs z hz) hd).trans Complex.ofReal_one,
    extend_positive (hs z hz) one_pos hd hp,extend_ricci hz one_pos hs hd⟩

end Patch
end PolarVolumes.Analytic
