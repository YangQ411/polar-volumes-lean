import Results.WeightedGap
import Results.Sublevel

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set
open scoped ContDiff
open Transverse Transverse.Sublevel
variable {V : VF} {φ φ₀ w k : Plane → ℝ} {K : Set Plane} {p p₀ : Plane → Plane} {t : ℝ}

def determinant (φ : Plane → ℝ) (x : Plane) :=
  Hess φ x 0 0 * Hess φ x 1 1 - (Hess φ x 0 1)^2

def cof (φ k : Plane → ℝ) (i : I) (x : Plane) :=
  if i = 0 then Hess φ x 1 1 * D 0 k x - Hess φ x 0 1 * D 1 k x
  else Hess φ x 0 0 * D 1 k x - Hess φ x 0 1 * D 0 k x

/-- H⁻¹ ∇k obtained by the two-by-two adjugate. -/
def gradField (φ k : Plane → ℝ) : VF :=
  fun i x => cof φ k i x / determinant φ x

/-- The linearization tr(H⁻¹ D²k), in the real coordinates of the path. -/
def lap (φ k : Plane → ℝ) (x : Plane) :=
  (Hess φ x 1 1 * Hess k x 0 0 + Hess φ x 0 0 * Hess k x 1 1 -
    2 * Hess φ x 0 1 * Hess k x 0 1) / determinant φ x

lemma field_action (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (k : Plane → ℝ) (i : I) :
    D i k = action φ (gradField φ k) i := by
  funext x
  have hn : determinant φ x ≠ 0 := (positive_det hφ hp x).2.ne'
  have hc : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
  fin_cases i <;> simp [action,gradField,cof,hc] <;> field_simp <;> unfold determinant <;> ring

lemma field_smooth (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (hk : ContDiff ℝ ∞ k) :
    Smooth (gradField φ k) := by
  have hs (i j : I) : ContDiff ℝ ∞ (fun x => Hess φ x i j) := D_inf (D_inf hφ i) j
  have hd : ContDiff ℝ ∞ (determinant φ) := ((hs 0 0).mul (hs 1 1)).sub ((hs 0 1).pow 2)
  intro i
  refine ContDiff.div ?_ hd (fun x => (positive_det hφ hp x).2.ne')
  fin_cases i
  · exact ((hs 1 1).mul (D_inf hk 0)).sub ((hs 0 1).mul (D_inf hk 1))
  · exact ((hs 0 0).mul (D_inf hk 1)).sub ((hs 0 1).mul (D_inf hk 0))

lemma cof_div (hφ : ContDiff ℝ ∞ φ) (hk : ContDiff ℝ ∞ k) (x : Plane) :
    div (cof φ k) x =
      Hess φ x 1 1 * Hess k x 0 0 + Hess φ x 0 0 * Hess k x 1 1 -
        2 * Hess φ x 0 1 * Hess k x 0 1 := by
  have d (i j l a b c : I) (u : I) :
      D u (fun y => Hess φ y i j * D l k y - Hess φ y a b * D c k y) x =
      D u (D j (D i φ)) x * D l k x + Hess φ x i j * Hess k x l u -
      (D u (D b (D a φ)) x * D c k x + Hess φ x a b * Hess k x c u) := by
    rw [d_sub (diff_mul (hess_diff hφ _ _) (D_diff hk _))
      (diff_mul (hess_diff hφ _ _) (D_diff hk _)),
      d_mul (hess_diff hφ _ _) (D_diff hk _),d_mul (hess_diff hφ _ _) (D_diff hk _)]
    rfl
  have h : D 0 (D 1 (D 1 φ)) x = D 1 (D 1 (D 0 φ)) x := by
    rw [commute (D_inf hφ 1) x 0 1,
      show D 0 (D 1 φ) = D 1 (D 0 φ) from funext fun y => commute hφ y _ _]
  have hc : Hess k x 1 0 = Hess k x 0 1 := commute hk x 0 1
  change D 0 (fun y => Hess φ y 1 1 * D 0 k y - Hess φ y 0 1 * D 1 k y) x +
    D 1 (fun y => Hess φ y 0 0 * D 1 k y - Hess φ y 0 1 * D 0 k y) x = _
  rw [d,d,h,hc,commute (D_inf hφ 0) x 1 0]
  ring

lemma weighted_eq_lap (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ) (hk : ContDiff ℝ ∞ k)
    (hw : ContDiff ℝ ∞ w) (he : determinant φ = density w) :
    weighted w (gradField φ k) = lap φ k := by
  let V := gradField φ k
  have hc (i : I) : cof φ k i = fun x => density w x * V i x := by
    funext x
    unfold V gradField
    rw [← he,mul_div_cancel₀ _ (show determinant φ x ≠ 0 from (positive_det hφ hp x).2.ne')]
  have h (i : I) (x : Plane) : D i (cof φ k i) x =
      density w x * (-3 * D i w x) * V i x + density w x * D i (V i) x := by
    rw [hc i,d_mul ((density_smooth hw).differentiable (by simp))
      ((field_smooth hφ hp hk i).differentiable (by simp)),density_D hw]
  funext x
  rw [lap,← cof_div hφ hk,he,eq_div_iff (density_pos w x).ne',div,h,h]
  unfold weighted div
  unfold V
  ring

lemma directional_D (h : ContDiff ℝ ∞ φ) (hd : Directional φ p) (i : I) (x : Plane) :
    D i φ x = p x i := by
  have hl : HasDerivAt (fun t : ℝ => x + t • e i) (e i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (e i)).const_add x
  have h₁ := ((h.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hl (by simp)).unique (hd x (e i))
  unfold D
  rw [h₁]
  fin_cases i <;> simp [dot,e]

lemma det_grad (h : ContDiff ℝ ∞ φ) (hd : Directional φ p)
    (hp : Differentiable ℝ p) (x : Plane) : determinant φ x = (fderiv ℝ p x).det := by
  have hh (i j : I) : Hess φ x i j = fderiv ℝ p x (e j) i := by
    rw [Hess,show D i φ = fun a => p a i from funext (directional_D h hd i)]
    unfold D
    exact DFunLike.congr_fun
      ((hasFDerivAt_apply (𝕜 := ℝ) i (p x)).comp x (hp x).hasFDerivAt).fderiv _
  have H := LinearMap.det_toMatrix' (fderiv ℝ p x).toLinearMap
  rw [Matrix.det_fin_two] at H
  simp only [LinearMap.toMatrix'_apply] at H
  have h₁ : Hess φ x 1 0 = Hess φ x 0 1 := commute h x 0 1
  refine Eq.trans ?_ H
  change determinant φ x = fderiv ℝ p x (e 0) 0 * fderiv ℝ p x (e 1) 1 -
    fderiv ℝ p x (e 1) 0 * fderiv ℝ p x (e 0) 1
  rw [← hh,← hh,← hh,← hh,h₁,determinant,pow_two]

def hm (φ : Plane → ℝ) (x : Plane) : Matrix I I ℝ := Matrix.of (Hess φ x)

lemma lap_eq_trace (hφ : ContDiff ℝ ∞ φ) (hk : ContDiff ℝ ∞ k) (x : Plane) :
    lap φ k x = ((hm φ x)⁻¹ * hm k x).trace := by
  have h (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) : Hess g x 1 0 = Hess g x 0 1 :=
    commute hg x 0 1
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,Matrix.trace_smul,
    Matrix.det_fin_two,Matrix.adjugate_fin_two]
  simp [hm,lap,determinant,Matrix.trace_fin_two,Matrix.vecHead,Matrix.vecTail,h _ hφ,h _ hk,
    pow_two,div_eq_mul_inv]
  ring

lemma mix_path (φ φ₀ : Plane → ℝ) (t : ℝ) :
    mix φ φ₀ t 0 = path φ φ₀ t := by
  funext x
  simp [mix,path]

lemma field_mass (P : AtTime K φ φ₀ p p₀ t) :
    Integrable (density (mix φ φ₀ t 0)) := by
  rw [mix_path]
  exact (mass_eq P.convex P.compact P.smooth P.injective P.image P.equation).1.const_mul 9

lemma path_det (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ) :
    determinant φ = density (mix φ φ₀ t 0) := by
  rw [mix_path]
  funext x
  rw [det_grad hφ P.grad P.smooth,P.equation]
  rfl

/-- On the second path no nonzero smooth test with bounded transported
gradient and derivative can have shifted eigenvalue zero for 0 < t < 1. -/
theorem path_gap (P : AtTime K φ φ₀ p p₀ t) (ht : 0 < t)
    (hφ : ContDiff ℝ ∞ φ) (pφ : Positive φ)
    (h₀ : ContDiff ℝ ∞ φ₀) (h₀p : Positive φ₀)
    (hk : ContDiff ℝ ∞ k) (hb : Bounded (gradField φ k))
    (he : ∀ x, ((hm φ x)⁻¹ * hm k x).trace + 3*t*k x = 0) :
    k = 0 := by
  apply no_eigen hφ pφ h₀ h₀p hk (field_smooth hφ pφ hk) (field_action hφ pφ k)
    hb ⟨ht,P.time.2⟩ 0 (field_mass P)
  rw [weighted_eq_lap hφ pφ hk (mix_smooth hφ h₀ _ _) (path_det P hφ)]
  funext x
  rw [lap_eq_trace hφ hk x]
  linarith [he x]

end PolarVolumes.Gap
end