import Results.WeightedTrace

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set
open scoped ContDiff
variable {V : VF} {φ φ₀ w k g : Plane → ℝ}

def density (w : Plane → ℝ) (x : Plane) := 9 * Real.exp (-3 * w x)
def div (V : VF) (x : Plane) := D 0 (V 0) x + D 1 (V 1) x
def weighted (w : Plane → ℝ) (V : VF) (x : Plane) :=
  div V x - 3 * (D 0 w x * V 0 x + D 1 w x * V 1 x)
def accel (V : VF) (i : I) (x : Plane) :=
  D 0 (V i) x * V 0 x + D 1 (V i) x * V 1 x
def flux (w : Plane → ℝ) (V : VF) (i : I) (x : Plane) :=
  density w x * accel V i x
def correction (w : Plane → ℝ) (V : VF) (i : I) (x : Plane) :=
  density w x * (weighted w V x * V i x)
def total (w : Plane → ℝ) (V : VF) (i : I) (x : Plane) :=
  flux w V i x - correction w V i x

lemma density_pos (w : Plane → ℝ) (x : Plane) : 0 < density w x :=
  mul_pos (by norm_num) (Real.exp_pos _)

lemma density_smooth (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (density w) :=
  contDiff_const.mul (contDiff_const.mul hw).exp

lemma density_D (hw : ContDiff ℝ ∞ w) (i : I) (x : Plane) :
    D i (density w) x = density w x * (-3 * D i w x) := by
  have h := (hw.differentiable (by simp) x).hasFDerivAt
  have d := (hasFDerivAt_const (9:ℝ) x).fun_mul
    (((hasFDerivAt_const (-3:ℝ) x).fun_mul h).exp)
  unfold density D
  rw [d.fderiv]
  simp
  ring

lemma weighted_smooth (hw : ContDiff ℝ ∞ w) (hv : Smooth V) : ContDiff ℝ ∞ (weighted w V) :=
  ((D_inf (hv 0) 0).add (D_inf (hv 1) 1)).sub
    (contDiff_const.mul (((D_inf hw 0).mul (hv 0)).add ((D_inf hw 1).mul (hv 1))))

lemma accel_smooth (hv : Smooth V) : Smooth (accel V) :=
  fun i => ((D_inf (hv i) 0).mul (hv 0)).add ((D_inf (hv i) 1).mul (hv 1))

lemma flux_smooth (hw : ContDiff ℝ ∞ w) (hv : Smooth V) : Smooth (flux w V) :=
  fun i => (density_smooth hw).mul (accel_smooth hv i)

lemma total_smooth (hw : ContDiff ℝ ∞ w) (hv : Smooth V) : Smooth (total w V) :=
  fun i => (flux_smooth hw hv i).sub ((density_smooth hw).mul
    ((weighted_smooth hw hv).mul (hv i)))

lemma accel_D (hv : Smooth V) (i j : I) (x : Plane) :
    D i (accel V j) x = D i (D 0 (V j)) x * V 0 x + D 0 (V j) x * D i (V 0) x +
      (D i (D 1 (V j)) x * V 1 x + D 1 (V j) x * D i (V 1) x) := by
  have dv (t : I) := (hv t).differentiable (by simp)
  unfold accel
  rw [d_add (diff_mul (D_diff (hv j) 0) (dv 0)) (diff_mul (D_diff (hv j) 1) (dv 1)),
    d_mul (D_diff (hv j) 0) (dv 0),d_mul (D_diff (hv j) 1) (dv 1)]

lemma weighted_D (hw : ContDiff ℝ ∞ w) (hv : Smooth V) (i : I) (x : Plane) :
    D i (weighted w V) x =
      D i (D 0 (V 0)) x + D i (D 1 (V 1)) x -
        3 * (D i (D 0 w) x * V 0 x + D 0 w x * D i (V 0) x +
          (D i (D 1 w) x * V 1 x + D 1 w x * D i (V 1) x)) := by
  have dv (t : I) := (hv t).differentiable (by simp)
  have ha := diff_add (D_diff (hv 0) 0) (D_diff (hv 1) 1)
  have hb := diff_add (diff_mul (D_diff hw 0) (dv 0)) (diff_mul (D_diff hw 1) (dv 1))
  unfold weighted div
  rw [d_sub ha (diff_mul (differentiable_const _) hb),d_const hb,
    d_add (D_diff (hv 0) 0) (D_diff (hv 1) 1),
    d_add (diff_mul (D_diff hw 0) (dv 0)) (diff_mul (D_diff hw 1) (dv 1)),
    d_mul (D_diff hw 0) (dv 0),d_mul (D_diff hw 1) (dv 1)]

lemma flux_D (hw : ContDiff ℝ ∞ w) (hv : Smooth V) (i : I) (x : Plane) :
    D i (flux w V i) x = density w x * (-3 * D i w x) * accel V i x +
      density w x * D i (accel V i) x := by
  unfold flux
  rw [d_mul ((density_smooth hw).differentiable (by simp))
    ((accel_smooth hv i).differentiable (by simp)),density_D hw]

theorem flux_div (hw : ContDiff ℝ ∞ w) (hv : Smooth V) (x : Plane) :
    div (flux w V) x = density w x *
      (squareTrace V x + 3 * Q w x (val V x) +
        D 0 (weighted w V) x * V 0 x + D 1 (weighted w V) x * V 1 x) := by
  simp only [div,flux_D hw hv,accel_D hv,weighted_D hw hv]
  rw [commute (hv 0) x 1 0,commute (hv 1) x 1 0]
  simp only [squareTrace,Q,val,Fin.sum_univ_two,Hess,accel]
  ring

lemma correction_D (hw : ContDiff ℝ ∞ w) (hv : Smooth V) (i : I) (x : Plane) :
    D i (correction w V i) x =
      density w x * (-3 * D i w x) * (weighted w V x * V i x) +
      density w x * (D i (weighted w V) x * V i x + weighted w V x * D i (V i) x) := by
  have hg := (weighted_smooth hw hv).differentiable (by simp)
  have hi := (hv i).differentiable (by simp)
  unfold correction
  rw [d_mul ((density_smooth hw).differentiable (by simp)) (diff_mul hg hi),density_D hw,
    d_mul hg hi]

theorem bochner_div (hw : ContDiff ℝ ∞ w) (hv : Smooth V) (x : Plane) :
    div (total w V) x = density w x *
      (squareTrace V x + 3 * Q w x (val V x) - weighted w V x ^ 2) := by
  have hd (i) := d_sub ((flux_smooth hw hv i).differentiable (by simp))
    (((density_smooth hw).mul ((weighted_smooth hw hv).mul (hv i))).differentiable (by simp)) i x
  have he : div (total w V) x = div (flux w V) x - div (correction w V) x := by
    have h (i : I) : D i (total w V i) x = D i (flux w V i) x - D i (correction w V i) x := hd i
    rw [div,div,div,h,h]
    ring
  rw [he,flux_div hw hv,div,correction_D hw hv,correction_D hw hv]
  unfold weighted div
  ring

/-- The shift cancels exactly against the current Hessian in the second path.
The constant absorbs normalization of the potential. -/
def mix (φ φ₀ : Plane → ℝ) (t c : ℝ) (x : Plane) :=
  t * φ x + (1-t) * φ₀ x + c

lemma mix_smooth (hφ : ContDiff ℝ ∞ φ) (h₀ : ContDiff ℝ ∞ φ₀) (t c : ℝ) :
    ContDiff ℝ ∞ (mix φ φ₀ t c) :=
  ((contDiff_const.mul hφ).add (contDiff_const.mul h₀)).add contDiff_const

lemma mix_D (hφ : ContDiff ℝ ∞ φ) (h₀ : ContDiff ℝ ∞ φ₀) (t c : ℝ) (i : I) :
    D i (mix φ φ₀ t c) = fun x => t * D i φ x + (1-t) * D i φ₀ x := by
  have h := hφ.differentiable (by simp)
  have h' := h₀.differentiable (by simp)
  have hd := diff_mul (differentiable_const (𝕜 := ℝ) t) h
  have hd' := diff_mul (differentiable_const (𝕜 := ℝ) (1-t)) h'
  funext x
  unfold mix
  rw [d_add (diff_add hd hd') (differentiable_const c),d_add hd hd',d_const h,d_const h']
  simp [D]

lemma mix_H (hφ : ContDiff ℝ ∞ φ) (h₀ : ContDiff ℝ ∞ φ₀) (t c : ℝ) (i j : I) (x : Plane) :
    Hess (mix φ φ₀ t c) x i j = t * Hess φ x i j + (1-t) * Hess φ₀ x i j := by
  unfold Hess
  rw [mix_D hφ h₀,d_add (diff_mul (differentiable_const _) (D_diff hφ i))
    (diff_mul (differentiable_const _) (D_diff h₀ i)),d_const (D_diff hφ i),d_const (D_diff h₀ i)]

theorem eigen_div (hφ : ContDiff ℝ ∞ φ) (h₀ : ContDiff ℝ ∞ φ₀) (hk : ContDiff ℝ ∞ k)
    (hv : Smooth V) (he : ∀ i, D i k = action φ V i) (t c : ℝ)
    (hl : weighted (mix φ φ₀ t c) V = fun x => (-3*t) * k x) (x : Plane) :
    div (flux (mix φ φ₀ t c) V) x = density (mix φ φ₀ t c) x *
      (squareTrace V x + 3 * (1-t) * Q φ₀ x (val V x)) := by
  rw [flux_div (mix_smooth hφ h₀ _ _) hv,hl,d_const (hk.differentiable (by simp)),
    d_const (hk.differentiable (by simp)),he,he]
  simp only [Q,Fin.sum_univ_two,val,mix_H hφ h₀,action]
  ring

end PolarVolumes.Gap
end