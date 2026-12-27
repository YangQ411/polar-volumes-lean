import Results.WeightedPath

noncomputable section
namespace PolarVolumes.RealTrace
open Area Gap Filter Topology
open scoped ContDiff Matrix

variable {f g : Plane → ℝ} (B : Plane ≃L[ℝ] Plane)

def basisMatrix : Matrix I I ℝ := Matrix.of fun i j => B (Gap.e j) i

lemma plane_sum (v : Plane) : v = v 0 • Gap.e 0 + v 1 • Gap.e 1 := by
  ext i
  fin_cases i <;> simp [Gap.e]

lemma basis_apply (v : Plane) : basisMatrix B *ᵥ v = B v := by
  ext i
  conv_rhs => rw [plane_sum v]
  simp [basisMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm]

lemma basis_inv : basisMatrix B.symm * basisMatrix B = 1 := by
  ext i j
  change (basisMatrix B.symm *ᵥ B (Gap.e j)) i = _
  rw [basis_apply,B.symm_apply_apply]
  simp [Gap.e,Matrix.one_apply,Pi.single_apply]

lemma basis_ne : (basisMatrix B).det ≠ 0 := by
  intro h
  have e := congrArg Matrix.det (basis_inv B)
  simp [Matrix.det_mul,h] at e

lemma D_pull (hf : ContDiff ℝ ∞ f) (i : I) :
    D i (f ∘ B) = fun y =>
      B (Gap.e i) 0 * D 0 f (B y) + B (Gap.e i) 1 * D 1 f (B y) := by
  funext x
  unfold D
  rw [fderiv_comp x (hf.differentiable (by simp) (B x)) B.differentiableAt,
    B.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (B x) (B (Gap.e i)) = _
  conv_lhs => rw [plane_sum (B (Gap.e i))]
  simp

lemma pull_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (f ∘ B) := hf.comp B.contDiff

theorem hm_pull (hf : ContDiff ℝ ∞ f) (x : Plane) :
    hm (f ∘ B) x = (basisMatrix B)ᵀ * hm f (B x) * basisMatrix B := by
  ext i j
  have h (k : I) := (pull_smooth B (D_inf hf k)).differentiable (by simp)
  change D j (D i (f ∘ B)) x = _
  rw [D_pull B hf i]
  change D j (fun y => B (Gap.e i) 0 * ((D 0 f) ∘ B) y +
    B (Gap.e i) 1 * ((D 1 f) ∘ B) y) x = _
  rw [d_add (diff_mul (differentiable_const _) (h 0))
          (diff_mul (differentiable_const _) (h 1)),
    d_const (h 0),d_const (h 1),D_pull B (D_inf hf 0),D_pull B (D_inf hf 1)]
  simp only [basisMatrix,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,
    Matrix.of_apply,hm,Hess]
  ring

theorem positive_pull (hf : ContDiff ℝ ∞ f) (hp : Positive f) : Positive (f ∘ B) := by
  intro x v hv
  have e : B v ≠ 0 := fun h => hv (B.injective (h.trans (map_zero B).symm))
  have h := hp (B x) (B v) e
  change 0 < B v ⬝ᵥ (hm f (B x) *ᵥ B v) at h
  change 0 < v ⬝ᵥ (hm (f ∘ B) x *ᵥ v)
  rw [hm_pull B hf,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,basis_apply]
  exact h

lemma det_hm (hf : ContDiff ℝ ∞ f) (x : Plane) :
    (hm f x).det = determinant f x := by
  simp [Matrix.det_fin_two,hm,determinant,show Hess f x 1 0 = Hess f x 0 1 from
    commute hf x 0 1,sq]

theorem determinant_pull (hf : ContDiff ℝ ∞ f) (x : Plane) :
    determinant (f ∘ B) x = (basisMatrix B).det^2 * determinant f (B x) := by
  rw [← det_hm (pull_smooth B hf),hm_pull B hf,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,det_hm hf]
  ring

lemma lap_pos (hf : ContDiff ℝ ∞ f) (hp : Positive f)
    (hg : ContDiff ℝ ∞ g) (hq : Positive g) (x : Plane) : 0 < lap f g x := by
  obtain ⟨ha,hd⟩ := positive_det hf hp x
  obtain ⟨hu,he⟩ := positive_det hg hq x
  refine div_pos ?_ hd
  apply pos_of_mul_pos_right _ (mul_pos ha hu).le
  nlinarith only [mul_pos (sq_pos_of_pos hu) hd, mul_pos (sq_pos_of_pos ha) he,
    sq_nonneg (Hess f x 0 1 * Hess g x 0 0 - Hess f x 0 0 * Hess g x 0 1)]

theorem lap_pull (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    lap (f ∘ B) (g ∘ B) = lap f g ∘ B := by
  funext x
  have hu : IsUnit (basisMatrix B).det := isUnit_iff_ne_zero.mpr (basis_ne B)
  have ht : IsUnit (basisMatrix B)ᵀ.det := by rw [Matrix.det_transpose]; exact hu
  rw [lap_eq_trace (pull_smooth B hf) (pull_smooth B hg),Function.comp_apply,
    lap_eq_trace hf hg,hm_pull B hf,hm_pull B hg,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (basisMatrix B)ᵀ⁻¹ (basisMatrix B)ᵀ,Matrix.nonsing_inv_mul _ ht,
    Matrix.one_mul,← Matrix.mul_assoc (hm f (B x))⁻¹,← Matrix.mul_assoc,
    Matrix.trace_mul_cycle,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]

lemma log_lap_smooth (hf : ContDiff ℝ ∞ f) (hp : Positive f)
    (hg : ContDiff ℝ ∞ g) (hq : Positive g) :
    ContDiff ℝ ∞ (fun x => Real.log (lap f g x)) := by
  have hs (w : Plane → ℝ) (h : ContDiff ℝ ∞ w) (i j : I) :
      ContDiff ℝ ∞ (fun y => Hess w y i j) := D_inf (D_inf h i) j
  have hd : ContDiff ℝ ∞ (determinant f) :=
    ((hs _ hf 0 0).mul (hs _ hf 1 1)).sub ((hs _ hf 0 1).pow 2)
  have hl : ContDiff ℝ ∞ (lap f g) :=
    ((((hs _ hf 1 1).mul (hs _ hg 0 0)).add ((hs _ hf 0 0).mul (hs _ hg 1 1))).sub
      ((contDiff_const.mul (hs _ hf 0 1)).mul (hs _ hg 0 1))).div hd
      (fun x => (positive_det hf hp x).2.ne')
  exact hl.log (fun x => (lap_pos hf hp hg hq x).ne')

set_option maxHeartbeats 800000 in
theorem lap_log_pull (hf : ContDiff ℝ ∞ f) (hp : Positive f)
    (hg : ContDiff ℝ ∞ g) (hq : Positive g) :
    lap (f ∘ B) (fun x => Real.log (lap (f ∘ B) (g ∘ B) x)) =
      lap f (fun x => Real.log (lap f g x)) ∘ B := by
  rw [lap_pull B hf hg]
  simpa only [Function.comp_def] using
    lap_pull (f:=f) (g:=fun y => Real.log (lap f g y)) B hf (log_lap_smooth hf hp hg hq)

theorem path_pull (hf : ContDiff ℝ ∞ f) (hp : Positive f)
    (hg : ContDiff ℝ ∞ g) (hq : Positive g) {σ t c : ℝ}
    (he : ∀ y, Real.log (determinant f y) =
      (1-σ)*Real.log (determinant g y) - 3*σ*(t*f y + (1-t)*g y)+c) (x : Plane) :
    Real.log (determinant (f ∘ B) x) =
      (1-σ)*Real.log (determinant (g ∘ B) x) - 3*σ*(t*(f ∘ B) x + (1-t)*(g ∘ B) x) +
      (c+2*σ*Real.log |(basisMatrix B).det|) := by
  have d := pow_ne_zero 2 (basis_ne B)
  rw [determinant_pull B hf,determinant_pull B hg,
    Real.log_mul d (show determinant f (B x) ≠ 0 from (positive_det hf hp _).2.ne'),
    Real.log_mul d (show determinant g (B x) ≠ 0 from (positive_det hg hq _).2.ne'),
    Real.log_pow,Real.log_abs,he,Function.comp_apply,Function.comp_apply]
  norm_num
  ring

#print axioms hm_pull
#print axioms positive_pull
#print axioms determinant_pull
#print axioms lap_pull
#print axioms lap_log_pull
#print axioms path_pull
end PolarVolumes.RealTrace
