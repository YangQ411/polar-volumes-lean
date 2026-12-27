import Results.IntrinsicRicci

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Set Filter
open scoped ContDiff Topology ComplexOrder ComplexConjugate Matrix
variable {z : W} {G : W → Mat} {f : W → ℝ}

def Christoffel (G : W → Mat) (z v x : W) := (gamma v G z) *ᵥ x

lemma hol_add (u v : W) (g : W → ℂ) :
    hol (u+v) g z = hol u g z + hol v g z := by
  simp only [hol,smul_add,map_add]
  ring

lemma hol_smul (c : ℂ) (v : W) (g : W → ℂ) :
    hol (c • v) g z = c * hol v g z := by
  have e : c • v = c.re • v + c.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul,mul_smul]
    simp [Complex.coe_smul]
  rw [e,hol_add]
  simp only [hol,smul_comm Complex.I (_ : ℝ),smul_smul,Complex.I_mul_I,
    neg_one_smul,map_neg,map_smul,Complex.real_smul]
  conv_rhs => lhs; rw [← Complex.re_add_im c]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma hol_expand (v : W) (g : W → ℂ) :
    hol v g z = ∑ j, v j * hol (unit j) g z := by
  let D : W →ₗ[ℂ] ℂ := {
    toFun := fun u => hol u g z
    map_add' := fun u v => hol_add u v g
    map_smul' := fun c u => hol_smul c u g }
  change D v = _
  conv_lhs => rw [decomp v,map_sum]
  exact Finset.sum_congr rfl fun j _ => hol_smul _ _ _

lemma gamma_expand (v : W) (i k : Fin 3) :
    gamma v G z i k = ∑ j, v j * gamma (unit j) G z i k := by
  simp only [gamma,Matrix.mul_apply,del,Matrix.of_apply]
  simp_rw [hol_expand (z:=z) v,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem real_torsion_free (hf : ContDiffAt ℝ 3 f z) (v x : W) :
    Christoffel (matrix f) z v x = Christoffel (matrix f) z x v := by
  funext i
  simp only [Christoffel,Matrix.mulVec,dotProduct]
  simp_rw [gamma_expand (z:=z) v,gamma_expand (z:=z) x,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [torsion_free hf i j k]
    ring

lemma gamma_I (v : W) : gamma (Complex.I • v) G z = Complex.I • gamma v G z := by
  ext i j
  simp only [gamma,Matrix.mul_apply,del,Matrix.of_apply,hol_smul,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma real_entry {g k : W → ℂ} (he : k =ᶠ[𝓝 z] fun w => conj (g w))
    (hg : DifferentiableAt ℝ g z) (u : W) :
    fderiv ℝ g z u = hol u g z + conj (hol u k z) := by
  have h : fderiv ℝ k z = Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g z) :=
    he.fderiv_eq.trans (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  rw [hol,hol,h]
  have ht : conj (2 : ℂ) = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  simp [ht]
  ring

lemma metric_entry (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef)
    (u : W) (i j : Fin 3) :
    fderiv ℝ (fun w => matrix f w i j) z u =
      (matrix f z * gamma u (matrix f) z) i j +
      conj ((matrix f z * gamma u (matrix f) z) j i) := by
  rw [compatible hp]
  apply real_entry (g := fun w => matrix f w i j) (k := fun w => matrix f w j i)
  · filter_upwards [hf.eventually (by simp)] with w hw
    exact hermitian (hw.of_le (by norm_num)) _ _
  · exact (matrix_smooth hf i j).differentiableAt (by simp)

lemma form_diff (hf : ContDiffAt ℝ 4 f z) (u v : W) :
    DifferentiableAt ℝ (fun y => form f y u v) z := by
  have hd := (hf.fderiv_right (m:=3) (by norm_num)).fderiv_right (m:=2) (by norm_num)
  have hh (u v : W) : ContDiffAt ℝ 2 (fun w => H f w u v) z :=
    (hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hl (u v : W) : ContDiffAt ℝ 2 (fun w => L f w u v) z :=
    ((hh _ _).add (hh _ _)).div_const _
  have hc (u v : W) : ContDiffAt ℝ 2 (fun w => (L f w u v : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (hl u v)
  exact ((hc u v).add ((contDiffAt_const (c:=Complex.I)).mul (hc _ _))).differentiableAt (by simp)

lemma hol_sum (u : W) (b : Fin 3 → ℂ) (g : Fin 3 → W → ℂ)
    (hg : ∀ i, DifferentiableAt ℝ (g i) z) :
    hol u (fun w => ∑ i, b i * g i w) z = ∑ i, b i * hol u (g i) z := by
  have h (i : Fin 3) := (hasFDerivAt_const (b i) z).fun_mul (hg i).hasFDerivAt
  have hd := ((h 0).fun_add (h 1)).fun_add (h 2)
  simp only [Fin.sum_univ_three,hol]
  rw [hd.fderiv]
  simp
  ring

lemma hol_row (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef)
    (v x : W) (i : Fin 3) :
    hol v (fun w => form f w (unit i) x) z =
      form f z (unit i) (Christoffel (matrix f) z v x) := by
  have eq : (fun w => form f w (unit i) x) = fun w => ∑ j, x j * matrix f w i j :=
    funext fun w => expansion f w (unit i) x
  rw [eq,hol_sum v x (fun j w => matrix f w i j)
    (fun j => (matrix_smooth hf i j).differentiableAt (by simp)),expansion]
  change (∑ j, x j * del v (matrix f) z i j) =
    ∑ j, Christoffel (matrix f) z v x j * matrix f z i j
  rw [← compatible hp]
  simp only [Christoffel,Matrix.mulVec,dotProduct,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma hol_pairing (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef) (v x y : W) :
    hol v (fun w => form f w x y) z = form f z x (Christoffel (matrix f) z v y) := by
  have he : (fun w => form f w x y) =ᶠ[𝓝 z]
      fun w => ∑ i, conj (x i) * form f w (unit i) y := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact expansion_left (hw.of_le (by norm_num)) x y
  have hc : hol v (fun w => form f w x y) z =
      hol v (fun w => ∑ i, conj (x i) * form f w (unit i) y) z := by
    rw [hol,hol,he.fderiv_eq]
  rw [hc,hol_sum v (fun i => conj (x i)) (fun i w => form f w (unit i) y)
    (fun i => form_diff hf _ _),expansion_left (hf.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 4))]
  simp_rw [hol_row hf hp]

theorem form_derivative (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef) (v x y : W) :
    fderiv ℝ (fun w => form f w x y) z v =
      form f z (Christoffel (matrix f) z v x) y + form f z x (Christoffel (matrix f) z v y) := by
  have he : (fun w => form f w y x) =ᶠ[𝓝 z] fun w => conj (form f w x y) := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact hermitian (hw.of_le (by norm_num)) _ _
  rw [real_entry he (form_diff hf _ _),hol_pairing hf hp,hol_pairing hf hp,
    ← hermitian (hf.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 4)),add_comm]

lemma metric_re (f : W → ℝ) (z x y : W) :
    normalizedMetric f z x y = 2 * (form f z x y).re := by
  rw [metric_apply]
  simp [form]

theorem real_compatible (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef) (v x y : W) :
    fderiv ℝ (fun w => normalizedMetric f w x y) z v =
      normalizedMetric f z (Christoffel (matrix f) z v x) y +
        normalizedMetric f z x (Christoffel (matrix f) z v y) := by
  have hd := (Complex.reCLM.hasFDerivAt.comp z (form_diff hf x y).hasFDerivAt).const_smul (2:ℝ)
  have he : (fun w => normalizedMetric f w x y) =
      (2:ℝ) • (Complex.reCLM ∘ (fun w => form f w x y)) := funext fun w => metric_re _ _ _ _
  rw [he,hd.fderiv,metric_re,metric_re]
  simp [form_derivative hf hp,mul_add]

/-- The constant-frame Koszul formula for the actual real metric. -/
theorem koszul (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef) (x y v : W) :
    2 * normalizedMetric f z (Christoffel (matrix f) z x y) v =
      fderiv ℝ (fun w => normalizedMetric f w y v) z x +
      fderiv ℝ (fun w => normalizedMetric f w x v) z y -
      fderiv ℝ (fun w => normalizedMetric f w x y) z v := by
  have h₂ : ContDiffAt ℝ 2 f z := hf.of_le (by norm_num)
  have h₃ : ContDiffAt ℝ 3 f z := hf.of_le (by norm_num)
  rw [real_compatible hf hp,real_compatible hf hp,real_compatible hf hp,
    real_torsion_free h₃ y x,real_torsion_free h₃ v x,real_torsion_free h₃ v y,
    metric_symm h₂ (Christoffel (matrix f) z x v) y]
  ring

theorem koszul_unique (hf : ContDiffAt ℝ 4 f z) (hp : (matrix f z).PosDef) (x y b : W)
    (hb : ∀ v, 2 * normalizedMetric f z b v =
      fderiv ℝ (fun w => normalizedMetric f w y v) z x +
      fderiv ℝ (fun w => normalizedMetric f w x v) z y -
      fderiv ℝ (fun w => normalizedMetric f w x y) z v) :
    b = Christoffel (matrix f) z x y := by
  let c := Christoffel (matrix f) z x y
  have e (v : W) : normalizedMetric f z b v = normalizedMetric f z c v :=
    mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ((hb v).trans (koszul hf hp x y v).symm)
  by_contra hn
  have hd : b - c ≠ 0 := sub_ne_zero.mpr hn
  have he := (normalized_positive (hf.of_le (by norm_num)) hp _ hd).1
  rw [map_sub (normalizedMetric f z),sub_apply,e,sub_self] at he
  exact lt_irrefl _ he

end PolarVolumes.Analytic.Levi.Kaehler
end