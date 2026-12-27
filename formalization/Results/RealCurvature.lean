import Results.RealConnection

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Set Filter
open scoped ContDiff Topology ComplexOrder ComplexConjugate Matrix
variable {z : W} {G : W → Mat} {f : W → ℝ}

lemma del_mul {B : W → Mat}
    (hg : ∀ i j, DifferentiableAt ℝ (fun w => G w i j) z)
    (hb : ∀ i j, DifferentiableAt ℝ (fun w => B w i j) z) (x : W) :
    del x (fun w => G w * B w) z = del x G z * B z + G z * del x B z := by
  ext i j
  have h (k : Fin 3) := (hg i k).hasFDerivAt.fun_mul (hb k j).hasFDerivAt
  have d := ((h 0).fun_add (h 1)).fun_add (h 2)
  simp only [del,Matrix.of_apply,Matrix.mul_apply,Fin.sum_univ_three,Matrix.add_apply,hol]
  rw [d.fderiv]
  simp
  ring

lemma dd_zero (hg : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z) (x y : W) :
    del x (del y G) z = del y (del x G) z := by
  ext i j
  simp only [del,Matrix.of_apply,op_hol]
  exact commute (hg i j) _ _ _ _

theorem gamma_diff_eq (hg : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : ∀ᶠ w in 𝓝 z, (G w).PosDef) (x y : W) :
    del x (del y G) z =
      G z * (del x (gamma y G) z + gamma x G z * gamma y G z) := by
  have he : del x (del y G) z = del x (fun w => G w * gamma y G w) z := by
    ext i j
    have h : (fun w => del y G w i j) =ᶠ[𝓝 z] fun w => (G w * gamma y G w) i j := by
      filter_upwards [hp] with w hw
      rw [compatible hw]
    change hol x (fun w => del y G w i j) z = hol x (fun w => (G w * gamma y G w) i j) z
    rw [hol,hol,h.fderiv_eq]
  rw [he,del_mul (fun i j => (hg i j).differentiableAt (by simp))
    (gamma_diff hg hp.self_of_nhds y),← compatible hp.self_of_nhds,Matrix.mul_assoc,
    Matrix.mul_add,add_comm]

/-- The (2,0) curvature vanishes as a consequence of metric compatibility. -/
theorem no_pure (hg : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : ∀ᶠ w in 𝓝 z, (G w).PosDef) (x y : W) :
    del x (gamma y G) z + gamma x G z * gamma y G z =
    del y (gamma x G) z + gamma y G z * gamma x G z := by
  apply hp.self_of_nhds.isUnit.mul_left_cancel
  rw [← gamma_diff_eq hg hp,← gamma_diff_eq hg hp,dd_zero hg]

/-- Curvature endomorphism in a constant real coordinate frame. -/
def realCurve (x y : W) (G : W → Mat) (z : W) : Mat :=
  Matrix.of fun i j =>
    (fderiv ℝ (fun w => gamma y G w i j) z x + (gamma x G z * gamma y G z) i j) -
    (fderiv ℝ (fun w => gamma x G w i j) z y + (gamma y G z * gamma x G z) i j)

theorem mixed_only (hg : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : ∀ᶠ w in 𝓝 z, (G w).PosDef) (x y : W) :
    realCurve x y G z = curve y x G z - curve x y G z := by
  ext i j
  have h := congrArg (fun M : Mat => M i j) (no_pure hg hp x y)
  simp only [realCurve,Matrix.of_apply,Matrix.add_apply,Matrix.sub_apply,del,curve,hol,anti] at h ⊢
  linear_combination h

lemma curve_I (x y : W) : curve (Complex.I • x) y G z = (-Complex.I) • curve x y G z := by
  ext i j
  simp [curve,anti,smul_smul,Complex.I_mul_I]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma curve_I' (hg : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : (G z).PosDef) (x y : W) :
    curve x (Complex.I • y) G z = Complex.I • curve x y G z := by
  ext i j
  have d := (hasFDerivAt_const Complex.I z).fun_mul (gamma_diff hg hp y i j).hasFDerivAt
  simp only [curve,anti,Matrix.of_apply,gamma_I,Matrix.smul_apply,smul_eq_mul]
  rw [d.fderiv]
  simp
  ring

/-- Real covariant derivative in a constant direction. -/
def realCov (x : W) (G : W → Mat) (X : W → W) (z : W) : W :=
  fun i => fderiv ℝ (fun w => X w i) z x + Christoffel G z x (X z) i

theorem commutator_real (G : W → Mat) (z x y : W) (j : Fin 3) :
    realCov x G (realCov y G (fun _ => unit j)) z -
      realCov y G (realCov x G (fun _ => unit j)) z =
      realCurve x y G z *ᵥ unit j := by
  have h (v w : W) : realCov v G (fun _ => unit j) w = fun i => gamma v G w i j := by
    funext i
    simp [realCov,Christoffel,unit,Matrix.mulVec,dotProduct,Pi.single_apply]
  have e (v : W) : realCov v G (fun _ => unit j) = fun w i => gamma v G w i j := funext (h v)
  funext i
  rw [e,e]
  simp [realCov,Christoffel,realCurve,Matrix.mul_apply,Matrix.mulVec,dotProduct,unit,Pi.single_apply]

/-- Real coordinate trace in the real frame eᵢ, i eᵢ for x ↦ R(x,y)w. -/
def realRicci (G : W → Mat) (z y w : W) : ℝ :=
  ∑ i, (((realCurve (unit i) y G z *ᵥ w) i).re +
    ((realCurve (Complex.I • unit i) y G z *ᵥ w) i).im)

lemma real_trace_entry (hg : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : ∀ᶠ w in 𝓝 z, (G w).PosDef) (x y w : W) (i : Fin 3) :
    ((realCurve x y G z *ᵥ w) i).re + ((realCurve (Complex.I • x) y G z *ᵥ w) i).im =
      2 * ((curve y x G z *ᵥ w) i).re := by
  rw [mixed_only hg hp,mixed_only hg hp,curve_I,curve_I' hg hp.self_of_nhds]
  simp [Matrix.sub_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec]
  ring

lemma mixed_trace (hf : ContDiffAt ℝ 4 f z)
    (hp : ∀ᶠ w in 𝓝 z, (matrix f w).PosDef) (y w : W) :
    (∑ i, (curve y (unit i) (matrix f) z *ᵥ w) i) = ricci f z y w := by
  have he : ricci f z y w = ∑ j, w j * ricci f z y (unit j) := by
    rw [ricci,expansion]
    simp [ricci]
  rw [he]
  simp only [Matrix.mulVec,dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← contraction_ricci hf hp,contracted,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [curvature_entry,mul_comm]

theorem real_ricci (hf : ContDiffAt ℝ 4 f z)
    (hp : ∀ᶠ w in 𝓝 z, (matrix f w).PosDef) (y w : W) :
    realRicci (matrix f) z y w = 2 * (ricci f z y w).re := by
  rw [realRicci,← mixed_trace hf hp]
  simp_rw [real_trace_entry (matrix_smooth hf) hp,Complex.re_sum,Finset.mul_sum]

lemma gamma_add (x y : W) : gamma (x+y) G z = gamma x G z + gamma y G z := by
  ext i j
  simp only [gamma,Matrix.mul_apply,del,Matrix.of_apply,hol_add,mul_add,Finset.sum_add_distrib,
    Matrix.add_apply]

lemma gamma_smul (c : ℝ) (x : W) : gamma (c • x) G z = c • gamma x G z := by
  rw [← Complex.coe_smul]
  ext i j
  simp only [gamma,Matrix.mul_apply,del,Matrix.of_apply,hol_smul,Matrix.smul_apply,
    Complex.real_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma realCurve_add (hg : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : (G z).PosDef) (x u y : W) :
    realCurve (x+u) y G z = realCurve x y G z + realCurve u y G z := by
  ext i j
  have d := (gamma_diff hg hp x i j).hasFDerivAt.fun_add (gamma_diff hg hp u i j).hasFDerivAt
  simp only [realCurve,Matrix.of_apply,gamma_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,
    map_add,d.fderiv,add_apply]
  ring

lemma realCurve_smul (hg : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : (G z).PosDef) (c : ℝ) (x y : W) :
    realCurve (c • x) y G z = c • realCurve x y G z := by
  ext i j
  have d := (gamma_diff hg hp x i j).hasFDerivAt.const_smul c
  have e : fderiv ℝ (fun w => c • gamma x G w i j) z =
      c • fderiv ℝ (fun w => gamma x G w i j) z := d.fderiv
  simp only [realCurve,Matrix.of_apply,e,gamma_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,
    map_smul,smul_apply,smul_add,smul_sub]

def curvatureEnd (hg : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : (G z).PosDef) (y w : W) : W →ₗ[ℝ] W where
  toFun := fun x => realCurve x y G z *ᵥ w
  map_add' := by intro x u; rw [realCurve_add hg hp,Matrix.add_mulVec]
  map_smul' := by intro c x; rw [realCurve_smul hg hp,Matrix.smul_mulVec]; rfl

private def reAt (i : Fin 3) := (Complex.reCLM.comp (ContinuousLinearMap.proj i : W →L[ℝ] ℂ)).toLinearMap
private def imAt (i : Fin 3) := (Complex.imCLM.comp (ContinuousLinearMap.proj i : W →L[ℝ] ℂ)).toLinearMap

theorem real_trace (A : W →ₗ[ℝ] W) :
    LinearMap.trace ℝ W A =
      ∑ i, (((A (unit i)) i).re + ((A (Complex.I • unit i)) i).im) := by
  have hd (x : W) : x = ∑ i, ((reAt i x) • unit i + (imAt i x) • (Complex.I • unit i)) := by
    conv_lhs => rw [decomp x]
    refine Finset.sum_congr rfl fun i _ => ?_
    change x i • unit i = (x i).re • unit i + (x i).im • (Complex.I • unit i)
    conv_lhs => rw [← Complex.re_add_im (x i)]
    rw [add_smul,mul_smul]
    simp [Complex.coe_smul]
  have he : A = ∑ i, ((reAt i).smulRight (A (unit i)) +
      (imAt i).smulRight (A (Complex.I • unit i))) := by
    apply LinearMap.ext
    intro x
    conv_lhs => rw [hd x,map_sum]
    simp only [map_add,map_smul,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smulRight_apply]
  conv_lhs => rw [he,map_sum]
  simp only [map_add,LinearMap.trace_smulRight]
  rfl

theorem ricci_trace (hf : ContDiffAt ℝ 4 f z)
    (hp : ∀ᶠ w in 𝓝 z, (matrix f w).PosDef) (y w : W) :
    LinearMap.trace ℝ W (curvatureEnd (matrix_smooth hf) hp.self_of_nhds y w) =
      2 * (ricci f z y w).re := by
  rw [real_trace]
  exact real_ricci hf hp y w

lemma iterated_realCov (hg : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : (G z).PosDef) (x y w : W) (i : Fin 3) :
    realCov x G (realCov y G (fun _ => w)) z i =
    ∑ j, (fderiv ℝ (fun a => gamma y G a i j) z x +
      (gamma x G z * gamma y G z) i j) * w j := by
  have h : realCov y G (fun _ => w) = fun a => gamma y G a *ᵥ w := by
    funext a k
    simp [realCov,Christoffel]
  have d (j : Fin 3) := (gamma_diff hg hp y i j).hasFDerivAt.fun_mul (hasFDerivAt_const (w j) z)
  have dh := ((d 0).fun_add (d 1)).fun_add (d 2)
  rw [h,realCov,Christoffel,Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  rw [dh.fderiv]
  simp
  ring

theorem real_commutator (hg : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : (G z).PosDef) (x y w : W) :
    realCov x G (realCov y G (fun _ => w)) z -
      realCov y G (realCov x G (fun _ => w)) z =
        curvatureEnd hg hp y w x := by
  funext i
  rw [Pi.sub_apply,iterated_realCov hg hp,iterated_realCov hg hp]
  change _ = (realCurve x y G z *ᵥ w) i
  simp only [Matrix.mulVec,dotProduct,realCurve,Matrix.of_apply,sub_mul,Finset.sum_sub_distrib]

/-- A trace statement phrased solely in terms of the commutator of the
real covariant derivatives. -/
def RicciFlat (g : W → ℝ) (a : W) : Prop :=
  ∀ y w : W, ∃ A : W →ₗ[ℝ] W,
    (∀ x, A x = realCov x (matrix g) (realCov y (matrix g) (fun _ => w)) a -
      realCov y (matrix g) (realCov x (matrix g) (fun _ => w)) a) ∧
    LinearMap.trace ℝ W A = 0

theorem real_ricciFlat (hf : ContDiffAt ℝ 4 f z)
    (hp : ∀ᶠ w in 𝓝 z, (matrix f w).PosDef) (hr : ∀ y w, ricci f z y w = 0) :
    RicciFlat f z := by
  intro y w
  refine ⟨curvatureEnd (matrix_smooth hf) hp.self_of_nhds y w,fun x =>
    (real_commutator (matrix_smooth hf) hp.self_of_nhds x y w).symm,?_⟩
  rw [ricci_trace hf hp,hr]
  simp

theorem real_chart {ι : Type} [Fintype ι] {v : ι → PentagonToric.Vec} {b : Area.Plane}
    {S : Transverse.Solution (interior (Transverse.body v b))} (c : Patch.ChartConclusion v b S) :
    ∃ Φ : Moment.target v → ℝ, (∀ x, 0 < Φ x) ∧
      (∀ t : Reduction.T, ∀ x, Φ (Moment.twist t x) = Φ x) ∧
      (∀ s x, Φ (Patch.radial b s x) = Real.exp (2*s)*Φ x) ∧
      ∀ P : Patch v, ∀ a ∈ cylinder, RicciFlat (Φ ∘ P.write) a := by
  obtain ⟨Φ,hp,ht,hr,_,_,hc⟩ := c
  refine ⟨Φ,hp,ht,hr,fun P a ha => ?_⟩
  apply real_ricciFlat ((hc P a ha).1.of_le (by simp)) _ (hc P a ha).2.2.2.2.2.2
  filter_upwards [Patch.open_cylinder.eventually_mem ha] with x hx
  exact (hc P x hx).2.2.2.2.2.1

end PolarVolumes.Analytic.Levi.Kaehler
end