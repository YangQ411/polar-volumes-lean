import Results.CompactCone

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Set Filter
open scoped ContDiff Topology ComplexOrder ComplexConjugate Matrix

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def hol (v : W) (g : W → ℂ) (z : W) : ℂ :=
  (fderiv ℝ g z v - Complex.I * fderiv ℝ g z (Complex.I • v)) / 2

def anti (u : W) (g : W → ℂ) (z : W) : ℂ :=
  (fderiv ℝ g z u + Complex.I * fderiv ℝ g z (Complex.I • u)) / 2

def cr (f : W → ℝ) := Complex.ofRealCLM ∘ f

def del (v : W) (G : W → Mat) (z : W) : Mat :=
  Matrix.of fun i j => hol v (fun w => G w i j) z

/-- Connection on the holomorphic frame with conjugate slot first in the metric. -/
def gamma (v : W) (G : W → Mat) (z : W) : Mat := (G z)⁻¹ * del v G z

/-- Mixed curvature R(v, ū) in the holomorphic coordinate frame. -/
def curve (u v : W) (G : W → Mat) (z : W) : Mat :=
  Matrix.of fun i j => - anti u (fun w => gamma v G w i j) z

def logDet (G : W → Mat) (z : W) : ℝ := Real.log (G z).det.re

variable {z : W} {G : W → Mat} {f : W → ℝ}

lemma det_smooth {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffAt ℝ n (fun w => G w i j) z) :
    ContDiffAt ℝ n (fun w => (G w).det) z := by
  simp only [Matrix.det_fin_three]
  exact ((((((h _ _).mul (h _ _)).mul (h _ _)).sub (((h _ _).mul (h _ _)).mul (h _ _))).sub
    (((h _ _).mul (h _ _)).mul (h _ _))).add (((h _ _).mul (h _ _)).mul (h _ _))).add
    (((h _ _).mul (h _ _)).mul (h _ _)) |>.sub (((h _ _).mul (h _ _)).mul (h _ _))

lemma inv_smooth {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffAt ℝ n (fun w => G w i j) z) (hn : (G z).det ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ n (fun w => (G w)⁻¹ i j) z := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  apply (ContDiffAt.inv (det_smooth h) hn).mul
  simp only [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp <;>
    first | exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
          | exact ((h _ _).mul (h _ _)).neg.add ((h _ _).mul (h _ _))

set_option maxHeartbeats 600000 in
/-- Jacobi's identity in dimension three, with no invertibility assumption. -/
theorem jacobi (h : ∀ i j, DifferentiableAt ℝ (fun w => G w i j) z) (v : W) :
    hol v (fun w => (G w).det) z = ((G z).adjugate * del v G z).trace := by
  have m (i j k l p q : Fin 3) :=
    (((h i j).hasFDerivAt.fun_mul (h k l).hasFDerivAt).fun_mul (h p q).hasFDerivAt)
  have hd := (((((m 0 0 1 1 2 2).fun_sub (m 0 0 1 2 2 1)).fun_sub
    (m 0 1 1 0 2 2)).fun_add (m 0 1 1 2 2 0)).fun_add
    (m 0 2 1 0 2 1)).fun_sub (m 0 2 1 1 2 0)
  simp only [Matrix.det_fin_three]
  rw [hol,hd.fderiv]
  simp [Matrix.trace_fin_three,Matrix.vecHead,Matrix.vecTail,Matrix.adjugate_fin_three,del,hol]
  ring

lemma hol_cr (hf : DifferentiableAt ℝ f z) (v : W) :
    hol v (cr f) z = ((fderiv ℝ f z v : ℂ) - Complex.I * (fderiv ℝ f z (Complex.I • v) : ℂ)) / 2 := by
  rw [hol,cr,(Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
  rfl

lemma anti_hol (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    anti u (hol v (cr f)) z = form f z u v := by
  let d := fun v : W => cr (fun w => fderiv ℝ f w v)
  have h (t : W) := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      |>.hasFDerivAt.clm_apply (hasFDerivAt_const t z)
  have hd (t : W) := Complex.ofRealCLM.hasFDerivAt.comp z (h t)
  have he : hol v (cr f) =ᶠ[𝓝 z] (fun w => (d v w - Complex.I * d (Complex.I • v) w) / 2) := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact hol_cr (hy.differentiableAt (by norm_num)) v
  have p := ((hd v).fun_sub ((hasFDerivAt_const Complex.I z).fun_mul (hd (Complex.I • v)))).fun_mul (hasFDerivAt_const ((2:ℂ)⁻¹) z)
  rw [anti,he.fderiv_eq]
  unfold d cr
  simp only [div_eq_mul_inv]
  rw [p.fderiv]
  simp [form,L,H,smul_smul,Complex.I_mul_I]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma logDeriv {g : W → ℝ} (h : DifferentiableAt ℝ g z) (hp : 0 < g z) (v : W) :
    hol v (cr (fun w => Real.log (g w))) z = ((g z : ℂ))⁻¹ * hol v (cr g) z := by
  have d := h.hasFDerivAt.log hp.ne'
  rw [hol_cr d.differentiableAt,hol_cr h,d.fderiv]
  simp
  ring

theorem trace_gamma (h : ∀ i j, ContDiffAt ℝ 1 (fun w => G w i j) z)
    (hp : ∀ᶠ w in 𝓝 z, (G w).PosDef) (v : W) :
    (gamma v G z).trace = hol v (cr (logDet G)) z := by
  let g : W → ℝ := fun w => (G w).det.re
  have dg : DifferentiableAt ℝ g z :=
    Complex.reCLM.differentiableAt.comp z ((det_smooth h).differentiableAt (by simp))
  have hre : cr g =ᶠ[𝓝 z] fun w => (G w).det := by
    filter_upwards [hp] with w hw
    exact Complex.ext rfl (Complex.pos_iff.mp hw.det_pos).2
  have hp' : 0 < g z := (Complex.pos_iff.mp hp.self_of_nhds.det_pos).1
  have hcr : hol v (cr g) z = hol v (fun w => (G w).det) z := by
    rw [hol,hol,hre.fderiv_eq]
  have hgz : (g z : ℂ) = (G z).det := hre.self_of_nhds
  change (gamma v G z).trace = hol v (cr (fun w => Real.log (g w))) z
  rw [logDeriv dg hp' v,hgz,hcr,jacobi (fun i j => (h i j).differentiableAt (by simp)),gamma,
    Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

theorem compatible (hp : (G z).PosDef) (v : W) :
    G z * gamma v G z = del v G z := by
  rw [gamma,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit),
    Matrix.one_mul]

lemma hol_smooth {g : W → ℂ} {n : WithTop ℕ∞} (h : ContDiffAt ℝ (n+1) g z) (u : W) :
    ContDiffAt ℝ n (hol u g) z := by
  have d := h.fderiv_right (m:=n) le_rfl
  exact ((d.clm_apply contDiffAt_const).sub
    (contDiffAt_const.mul (d.clm_apply contDiffAt_const))).div_const _

lemma gamma_diff (h : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : (G z).PosDef) (v : W) (i j : Fin 3) :
    DifferentiableAt ℝ (fun w => gamma v G w i j) z := by
  have d (k : Fin 3) : DifferentiableAt ℝ (fun w => (G w)⁻¹ i k * del v G w k j) z := by
    apply ((inv_smooth h hp.det_pos.ne' i k).differentiableAt (by norm_num)).mul
    exact (hol_smooth (n:=1) (h k j) v).differentiableAt (by simp)
  simp only [gamma,Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    add_zero]
  exact (d 0).add ((d 1).add (d 2))

lemma anti_trace (h : ∀ i, DifferentiableAt ℝ (fun w => G w i i) z) (u : W) :
    anti u (fun w => (G w).trace) z =
      anti u (fun w => G w 0 0) z + anti u (fun w => G w 1 1) z +
      anti u (fun w => G w 2 2) z := by
  simp only [Matrix.trace_fin_three,anti]
  rw [(((h 0).hasFDerivAt.fun_add (h 1).hasFDerivAt).fun_add (h 2).hasFDerivAt).fderiv]
  simp
  ring

theorem trace_curve (h : ∀ i j, ContDiffAt ℝ 2 (fun w => G w i j) z)
    (hp : ∀ᶠ w in 𝓝 z, (G w).PosDef) (u v : W) :
    (curve u v G z).trace = - form (logDet G) z u v := by
  have he : (fun w => (gamma v G w).trace) =ᶠ[𝓝 z] hol v (cr (logDet G)) := by
    have hn : ∀ᶠ w in 𝓝 z, ∀ i j, ContDiffAt ℝ 2 (fun y => G y i j) w :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => (h i j).eventually (by simp)
    filter_upwards [hn,hp.eventually_nhds] with w hw hw'
    exact trace_gamma (fun i j => (hw i j).of_le (by norm_num)) hw' v
  have hd : ContDiffAt ℝ 2 (logDet G) z :=
    (Complex.reCLM.contDiff.contDiffAt.comp z (det_smooth h)).log
      (Complex.pos_iff.mp hp.self_of_nhds.det_pos).1.ne'
  have hh : anti u (fun w => (gamma v G w).trace) z = form (logDet G) z u v := by
    rw [← anti_hol hd,anti,anti,he.fderiv_eq]
  rw [anti_trace (G := gamma v G) (fun i => gamma_diff h hp.self_of_nhds v i i) u] at hh
  rw [← hh, Matrix.trace_fin_three]
  simp only [curve,Matrix.of_apply]
  ring

lemma matrix_smooth (hf : ContDiffAt ℝ 4 f z) (i j : Fin 3) :
    ContDiffAt ℝ 2 (fun w => matrix f w i j) z := by
  have hd := (hf.fderiv_right (m:=3) (by norm_num)).fderiv_right (m:=2) (by norm_num)
  have hh (u v : W) : ContDiffAt ℝ 2 (fun w => H f w u v) z :=
    (hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hl (u v : W) : ContDiffAt ℝ 2 (fun w => L f w u v) z :=
    ((hh _ _).add (hh _ _)).div_const _
  have hc (u v : W) : ContDiffAt ℝ 2 (fun w => (L f w u v : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (hl u v)
  exact (hc _ _).add (contDiffAt_const.mul (hc _ _))

theorem curvature_trace_ricci (hf : ContDiffAt ℝ 4 f z)
    (hp : ∀ᶠ w in 𝓝 z, (matrix f w).PosDef) (u v : W) :
    (curve u v (matrix f) z).trace = ricci f z u v :=
  trace_curve (matrix_smooth hf) hp u v

/-- Directional Wirtinger derivatives with a signed imaginary part. -/
def op (c : ℂ) (u : W) (g : W → ℂ) (z : W) :=
  (fderiv ℝ g z u + c * fderiv ℝ g z (Complex.I • u)) / 2

lemma op_hol (u : W) (g : W → ℂ) : hol u g = op (-Complex.I) u g := by
  ext z
  simp [hol,op,sub_eq_add_neg]

lemma op_smooth {g : W → ℂ} {n : WithTop ℕ∞} (h : ContDiffAt ℝ (n+1) g z)
    (c : ℂ) (u : W) : ContDiffAt ℝ n (op c u g) z := by
  have d := h.fderiv_right (m:=n) le_rfl
  exact ((d.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (d.clm_apply contDiffAt_const))).div_const _

lemma dop {g : W → ℂ} (hg : ContDiffAt ℝ 2 g z) (a : ℂ) (u v : W) :
    fderiv ℝ (op a u g) z v = (fderiv ℝ (fderiv ℝ g) z v u +
      a * fderiv ℝ (fderiv ℝ g) z v (Complex.I • u)) / 2 := by
  have h (t : W) := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      |>.hasFDerivAt.clm_apply (hasFDerivAt_const t z)
  have p := ((h u).fun_add ((hasFDerivAt_const a z).fun_mul (h (Complex.I • u)))).fun_mul
    (hasFDerivAt_const ((2:ℂ)⁻¹) z)
  unfold op
  simp only [div_eq_mul_inv]
  rw [p.fderiv]
  simp
  ring

theorem commute {g : W → ℂ} (hg : ContDiffAt ℝ 2 g z) (a b : ℂ) (u v : W) :
    op a u (op b v g) z = op b v (op a u g) z := by
  have he := hg.isSymmSndFDerivAt (by simp)
  rw [op,op,dop hg,dop hg,dop hg,dop hg,
    he.eq u v,he.eq u (Complex.I • v),he.eq (Complex.I • u) v,
    he.eq (Complex.I • u) (Complex.I • v)]
  ring

lemma order (hf : ContDiffAt ℝ 2 f z) (u v : W) :
    hol v (anti u (cr f)) z = form f z u v := by
  have h : ContDiffAt ℝ 2 (cr f) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hf
  rw [← anti_hol hf]
  simp only [op_hol]
  exact commute h _ Complex.I v u

lemma symmetric_del (hf : ContDiffAt ℝ 3 f z) (u v w : W) :
    hol v (fun y => form f y u w) z = hol w (fun y => form f y u v) z := by
  have h : ContDiffAt ℝ 3 (cr f) z := Complex.ofRealCLM.contDiff.contDiffAt.comp z hf
  have ha : ContDiffAt ℝ 2 (anti u (cr f)) z := op_smooth (n:=2) h Complex.I u
  have he (x : W) : hol x (anti u (cr f)) =ᶠ[𝓝 z] fun y => form f y u x := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact order (hy.of_le (by norm_num)) u x
  have hc (a b : W) : hol a (fun y => form f y u b) z =
      hol a (hol b (anti u (cr f))) z := by
    rw [hol,hol,(he b).fderiv_eq]
  rw [hc,hc]
  simp only [op_hol]
  exact commute ha _ _ _ _

theorem torsion_free (hf : ContDiffAt ℝ 3 f z) (i j k : Fin 3) :
    gamma (unit j) (matrix f) z i k = gamma (unit k) (matrix f) z i j := by
  simp only [gamma,Matrix.mul_apply,del,Matrix.of_apply,matrix]
  exact Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (symmetric_del hf (unit l) (unit j) (unit k))

/-- In the holomorphic coordinate frame, the (1,0) part includes the
connection matrix. The (0,1) part differentiates coefficients. -/
def cov (v : W) (G : W → Mat) (X : W → W) (z : W) : W :=
  fun i => hol v (fun w => X w i) z + ∑ j, gamma v G z i j * X z j

def barCov (u : W) (X : W → W) (z : W) : W :=
  fun i => anti u (fun w => X w i) z

def commutator (u v : W) (G : W → Mat) (X : W → W) (z : W) :=
  cov v G (barCov u X) z - barCov u (cov v G X) z

lemma cov_unit (G : W → Mat) (v : W) (j : Fin 3) (z : W) :
    cov v G (fun _ => unit j) z = fun i => gamma v G z i j := by
  funext i
  simp [cov,unit,hol,Pi.single_apply]

lemma curvature_entry (G : W → Mat) (z u v : W) (i j : Fin 3) :
    commutator u v G (fun _ => unit j) z i = curve u v G z i j := by
  have h : cov v G (fun _ => unit j) = fun w i => gamma v G w i j :=
    funext (cov_unit G v j)
  have hz : barCov u (fun _ => unit j) = fun _ => 0 := by
    ext
    simp [barCov,anti]
  rw [commutator,h,hz]
  simp [cov,hol,barCov,curve]

/-- The Ricci contraction with the output index paired with the first
holomorphic input index, computed from the connection commutator. -/
def contracted (G : W → Mat) (z u : W) (j : Fin 3) : ℂ :=
  ∑ i, commutator u (unit i) G (fun _ => unit j) z i

theorem contraction_ricci (hf : ContDiffAt ℝ 4 f z)
    (hp : ∀ᶠ w in 𝓝 z, (matrix f w).PosDef) (u : W) (j : Fin 3) :
    contracted (matrix f) z u j = ricci f z u (unit j) := by
  rw [← curvature_trace_ricci hf hp,contracted,Matrix.trace]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag_apply,curvature_entry]
  have he : (fun w => gamma (unit i) (matrix f) w i j) =ᶠ[𝓝 z]
      (fun w => gamma (unit j) (matrix f) w i i) := by
    filter_upwards [hf.eventually (by simp)] with w hw
    exact torsion_free (hw.of_le (by norm_num)) i i j
  simp only [curve,Matrix.of_apply,anti,he.fderiv_eq]

theorem chart_contraction {g : W → ℝ} (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ g a)
    (hp : ∀ a ∈ cylinder, (matrix g a).PosDef)
    (hr : ∀ a ∈ cylinder, ∀ u v, ricci g a u v = 0)
    {a : W} (ha : a ∈ cylinder) (u : W) (j : Fin 3) :
    contracted (matrix g) a u j = 0 := by
  have h : ∀ᶠ x in 𝓝 a, (matrix g x).PosDef := by
    filter_upwards [Patch.open_cylinder.eventually_mem ha] with x hx
    exact hp x hx
  rw [contraction_ricci ((hs _ ha).of_le (by simp)) h,hr a ha]

/-- The curvature contraction on all charts of the same homogeneous potential. -/
theorem from_chart {ι : Type} [Fintype ι] {v : ι → PentagonToric.Vec} {b : Area.Plane}
    {S : Transverse.Solution (interior (Transverse.body v b))} (c : Patch.ChartConclusion v b S) :
    ∃ Φ : Moment.target v → ℝ, (∀ x, 0 < Φ x) ∧
      (∀ t : Reduction.T, ∀ x, Φ (Moment.twist t x) = Φ x) ∧
      (∀ s x, Φ (Patch.radial b s x) = Real.exp (2*s)*Φ x) ∧
      ∀ P : Patch v, ∀ a ∈ cylinder, ∀ (u : W) (j : Fin 3),
        contracted (matrix (Φ ∘ P.write)) a u j = 0 := by
  obtain ⟨Φ,hp,ht,hr,_,_,hc⟩ := c
  refine ⟨Φ,hp,ht,hr,fun P a ha => ?_⟩
  exact chart_contraction (g := Φ ∘ P.write)
    (fun x hx => (hc P x hx).1) (fun x hx => (hc P x hx).2.2.2.2.2.1)
    (fun x hx => (hc P x hx).2.2.2.2.2.2) ha

end PolarVolumes.Analytic.Levi.Kaehler
end