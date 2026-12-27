import Results.GraphInverse

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Set Filter Transverse
open scoped Topology ContDiff RealInnerProductSpace
abbrev DualPlane := Plane →L[ℝ] ℝ

def diag (x y z : ℝ) := Real.sqrt (x*z-y^2)

/-- Modified outside the positive cone, to obtain a globally continuous formula. -/
def radius (x y z : ℝ) := Real.sqrt (max |y| (|x|+|z| + 2 * diag x y z))

def piece (r a : ℝ) := a / r

theorem continuous_piece {r a : Plane → ℝ} (hr : Continuous r) (ha : Continuous a)
    (h : ∀ x, |a x| ≤ r x ^ 2) : Continuous (fun x => piece (r x) (a x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : r x = 0
  · rw [ContinuousAt,show piece (r x) (a x) = 0 by simp [piece,hx]]
    have ht : Tendsto (fun y => |r y|) (𝓝 x) (𝓝 0) := by
      simpa [hx] using (hr.abs.continuousAt (x:=x)).tendsto
    apply squeeze_zero_norm (fun y => ?_) ht
    rw [Real.norm_eq_abs,piece,abs_div]
    by_cases hy : r y = 0
    · simp [hy]
    rw [div_le_iff₀ (abs_pos.mpr hy),← sq,sq_abs]
    exact h _
  · exact ha.continuousAt.div hr.continuousAt hx

variable (a b c : Plane → ℝ)

def factor (x : Plane) : DualPlane →L[ℝ] ℂ :=
  let r := radius (a x) (b x) (c x)
  let d := diag (a x) (b x) (c x)
  let e := ContinuousLinearMap.apply ℝ ℝ (Pi.single (0:Fin 2) (1:ℝ) : Plane)
  let f := ContinuousLinearMap.apply ℝ ℝ (Pi.single (1:Fin 2) (1:ℝ) : Plane)
  e.smulRight ((piece r (a x+d) : ℂ) + (piece r (b x) : ℂ) * Complex.I) +
    f.smulRight ((piece r (b x) : ℂ) + (piece r (c x+d) : ℂ) * Complex.I)

theorem factor_continuous (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (factor a b c) := by
  let r := fun x => radius (a x) (b x) (c x)
  let d := fun x => diag (a x) (b x) (c x)
  have hd : Continuous d := by unfold d diag; fun_prop
  have hr : Continuous r := by unfold r radius diag; fun_prop
  have e (x) : |b x| ≤ r x ^ 2 ∧ |a x| + |c x| + 2*d x ≤ r x ^ 2 := by
    unfold r radius
    rw [Real.sq_sqrt (le_trans (abs_nonneg _) (le_max_left _ _))]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  have u := continuous_piece hr (ha.add hd) fun x =>
    (abs_add_le (a x) (d x)).trans (by
      have hdx : 0 ≤ d x := Real.sqrt_nonneg _
      rw [abs_of_nonneg hdx]
      linarith [(e x).2,abs_nonneg (c x)])
  have v := continuous_piece hr hb fun x => (e x).1
  have w := continuous_piece hr (hc.add hd) fun x =>
    (abs_add_le (c x) (d x)).trans (by
      have hdx : 0 ≤ d x := Real.sqrt_nonneg _
      rw [abs_of_nonneg hdx]
      linarith [(e x).2,abs_nonneg (a x)])
  let e := ContinuousLinearMap.apply ℝ ℝ (Pi.single (0:Fin 2) (1:ℝ) : Plane)
  let f := ContinuousLinearMap.apply ℝ ℝ (Pi.single (1:Fin 2) (1:ℝ) : Plane)
  letI : ContinuousAdd (DualPlane →L[ℝ] ℂ) :=
    (inferInstance : IsTopologicalAddGroup (DualPlane →L[ℝ] ℂ)).toContinuousAdd
  have va := Complex.continuous_ofReal.comp u
  have vb := Complex.continuous_ofReal.comp v
  have vc := Complex.continuous_ofReal.comp w
  exact (((ContinuousLinearMap.smulRightL ℝ DualPlane ℂ e).continuous.comp
    (va.add (vb.mul (continuous_const (y:=Complex.I))))).add
     ((ContinuousLinearMap.smulRightL ℝ DualPlane ℂ f).continuous.comp
       (vb.add (vc.mul (continuous_const (y:=Complex.I))))))


def first (α : DualPlane) := α (Pi.single 0 1)
def second (α : DualPlane) := α (Pi.single 1 1)

lemma scalar_factor (x y z u v : ℝ) (hx : 0 < x) (hz : 0 < z)
    (h : 0 < x*z-y^2) :
    let r := radius x y z
    let d := diag x y z
    (u*piece r (x+d) + v*piece r y)^2 + (u*piece r y + v*piece r (z+d))^2 =
    x*u^2 + 2*y*u*v + z*v^2 := by
  intro r d
  have hd : d^2 = x*z-y^2 := Real.sq_sqrt h.le
  have hp : 0 ≤ d := Real.sqrt_nonneg _
  have he : r^2 = x+z+2*d := by
    unfold r radius
    rw [Real.sq_sqrt (le_trans (abs_nonneg _) (le_max_left _ _)),
      abs_of_pos hx,abs_of_pos hz,max_eq_right]
    change |y| ≤ x+z+2*d
    exact (abs_le.mpr ⟨by nlinarith [sq_nonneg (x+z+2*y)],by nlinarith [sq_nonneg (x+z-2*y)]⟩)
  have hr : r ≠ 0 := by intro eq; rw [eq] at he; nlinarith
  unfold piece
  field_simp
  ring_nf
  nlinarith [congrArg (fun a => a*(x*u^2+2*y*u*v+z*v^2)) he,
    congrArg (fun a => a*(u^2+v^2)) hd]

theorem factor_norm (x : Plane) (α : DualPlane)
    (ha : 0 < a x) (hc : 0 < c x) (hd : 0 < a x*c x-(b x)^2) :
    ‖factor a b c x α‖^2 =
    a x*(first α)^2 + 2*b x*first α*second α + c x*(second α)^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [factor,Complex.real_smul]
  have h := scalar_factor (a x) (b x) (c x) (first α) (second α) ha hc hd
  simp only [first,second] at *
  linarith


open Label
abbrev e₀ : Plane := Pi.single 0 1
abbrev e₁ : Plane := Pi.single 1 1

theorem basis_expansion (d : Plane) : d = d 0 • e₀ + d 1 • e₁ := by
  ext i
  fin_cases i <;> simp [e₀,e₁]

def cotNorm (A : End2) (α : DualPlane) :=
  (A e₁ 1 * (first α)^2 - 2 * A e₁ 0 * first α * second α + A e₀ 0 * (second α)^2) / A.det

lemma det_pos_entries (A : End2) (h : 0 < A.det) (hs : A e₀ 1 = A e₁ 0) :
    0 < A e₁ 1/A.det * (A e₀ 0/A.det) - (-A e₁ 0/A.det)^2 := by
  have e : A.det = A e₀ 0 * A e₁ 1 - (A e₁ 0)^2 := by
    rw [det_two]
    change A e₀ 0 * A e₁ 1 - A e₁ 0 * A e₀ 1 = _
    rw [hs,sq]
  field_simp
  nlinarith

theorem square_root (y : Plane) (α : DualPlane) (A : End2)
    (h : 0 < A.det) (hs : A e₀ 1 = A e₁ 0)
    (h₀ : 0 < A e₀ 0) (h₁ : 0 < A e₁ 1)
    (he : a y = A e₁ 1 / A.det ∧ b y = -A e₁ 0 / A.det ∧ c y = A e₀ 0 / A.det) :
    ‖factor a b c y α‖^2 = cotNorm A α := by
  have hd := det_pos_entries A h hs
  rw [← he.1,← he.2.1,← he.2.2] at hd
  rw [factor_norm a b c y α (he.1.symm ▸ div_pos h₁ h) (he.2.2.symm ▸ div_pos h₀ h) hd,
    he.1,he.2.1,he.2.2,cotNorm]
  ring

theorem dual_cauchy (A : End2) (h : 0 < A.det) (hs : A e₀ 1 = A e₁ 0)
    (α : DualPlane) (d : Plane) : (α d)^2 ≤ cotNorm A α * dot (A d) d := by
  have e : α d = d 0 * first α + d 1 * second α := by
    conv_lhs => rw [basis_expansion d]
    simp [first,second,e₀,e₁]
  have m : dot (A d) d = A e₀ 0*(d 0)^2+2*A e₁ 0*d 0*d 1 + A e₁ 1*(d 1)^2 := by
    have mv : A d = d 0 • A e₀ + d 1 • A e₁ := by
      conv_lhs => rw [basis_expansion d]
      rw [map_add,map_smul,map_smul]
    rw [mv]
    simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hs]
    ring
  have hh : A.det = A e₀ 0*A e₁ 1 - (A e₁ 0)^2 := by
    simpa only [e₀,e₁,sq] using (det_two A).trans
      (show A e₀ 0 * A e₁ 1 - A e₁ 0 * A e₀ 1 = A e₀ 0 * A e₁ 1 - (A e₁ 0)^2 by rw [hs,sq])
  rw [e,m,cotNorm,div_mul_eq_mul_div,le_div_iff₀ h,hh]
  linarith only [sq_nonneg ((A e₁ 0*first α - A e₀ 0*second α)*d 0 +
    (A e₁ 1*first α - A e₁ 0*second α)*d 1)]

#print axioms factor_continuous
#print axioms square_root
#print axioms dual_cauchy
end PolarVolumes.Linearization.Model
