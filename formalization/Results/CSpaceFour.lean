import Results.CSpaceSeven
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution RealInnerProductSpace
set_option synthInstance.maxSize 7000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 260000
variable {V W : Set Z} {χ φ : Z → ℝ}

open scoped ENNReal

lemma axis_line (ht : Test W φ) (x : Z) (i : Idx) :
    ‖φ x‖ₑ ≤ ∫⁻ t : ℝ, ‖realGrad φ (x + t • axis i) i‖ₑ := by
  have ha : axis i ≠ 0 := by
    intro he
    have h := congrFun he i.1
    simp [axis] at h
    split at h <;> simp at h
  let p := fun t : ℝ => x + t • axis i
  have hp : Topology.IsClosedEmbedding p :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp (isClosedEmbedding_smul_left ha)
  have hc : ContDiff ℝ 1 p := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hh := HasCompactSupport.eNorm_le_lintegral_Ici_deriv
    ((ht.smooth.of_le (by simp)).comp hc)
    (ht.compact.comp_isClosedEmbedding hp) 0
  have hd (t : ℝ) : deriv (φ ∘ p) t = realGrad φ (p t) i := by
    have hd' : HasDerivAt p (axis i) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (axis i)).const_add x)
    exact ((ht.smooth.differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t hd').deriv
  simp only [Function.comp_apply,hd] at hh
  have he : p 0 = x := by simp [p]
  rw [he] at hh
  exact hh.trans (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl))

abbrev Quad := (ℝ × ℝ) × (ℝ × ℝ)
def flatten : Z ≃ᵐ Quad :=
  MeasurableEquiv.finTwoArrow.trans (Complex.measurableEquivRealProd.prodCongr
    Complex.measurableEquivRealProd)

theorem flatten_volume : MeasurePreserving flatten volume volume :=
  (Complex.volume_preserving_equiv_real_prod.prod Complex.volume_preserving_equiv_real_prod).comp
    (volume_preserving_finTwoArrow ℂ)

def runFour (x : Z) (q : Quad) : Z := x + q.1.1 • axis (0,0) + q.1.2 • axis (0,1) +
  q.2.1 • axis (1,0) + q.2.2 • axis (1,1)

lemma runFour_eq (x : Z) (q : Quad) : runFour x q = x + flatten.symm q := by
  have he : flatten.symm q = ![⟨q.1.1,q.1.2⟩,⟨q.2.1,q.2.2⟩] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  funext i
  fin_cases i <;> apply Complex.ext <;> simp [runFour,axis]
  
lemma four_integral (g : Z → ℝ≥0∞) (hg : Measurable g) (x : Z) :
    (∫⁻ z, g z) = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ c : ℝ, ∫⁻ d : ℝ, g (runFour x ((a,b),(c,d))) := by
  let F := fun q => g (runFour x q)
  have hF : Measurable F := by
    unfold F
    simp_rw [runFour_eq]
    exact hg.comp (measurable_const.add flatten.symm.measurable)
  have he : (∫⁻ z, g z) = ∫⁻ q, F q := by
    rw [← lintegral_add_left_eq_self g x,← flatten_volume.lintegral_comp hF]
    simp [F,runFour_eq]
  rw [he,Measure.volume_eq_prod,lintegral_prod F hF.aemeasurable]
  have hG : Measurable (fun p : ℝ × ℝ => ∫⁻ q, F (p,q) ∂(volume.prod volume)) := hF.lintegral_prod_right'
  rw [Measure.volume_eq_prod,lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun a => lintegral_congr fun b => ?_
  have ht : Measurable (fun q : ℝ × ℝ => F ((a,b),q)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact lintegral_prod _ ht.aemeasurable


def fourWord : List Idx := [(1,1),(1,0),(0,1),(0,0)]

lemma mixed_l1 (ht : Test W φ) (x : Z) :
    ‖φ x‖ ≤ ∫ z in W, ‖mixed fourWord φ z‖ := by
  have hm := mixed_test ht fourWord
  have he : ‖φ x‖ₑ ≤ ∫⁻ z, ‖mixed fourWord φ z‖ₑ := by
    rw [four_integral _ hm.smooth.continuous.measurable.eNorm x]
    apply (axis_line ht x (0,0)).trans
    refine lintegral_mono fun a => ?_
    apply (axis_line (ht.partial (0,0)) _ (0,1)).trans
    refine lintegral_mono fun b => ?_
    apply (axis_line ((ht.partial (0,0)).partial (0,1)) _ (1,0)).trans
    refine lintegral_mono fun c => ?_
    exact axis_line (((ht.partial (0,0)).partial (0,1)).partial (1,0)) _ (1,1)
  have hi : Integrable (mixed fourWord φ) := hm.smooth.continuous.integrable_of_hasCompactSupport hm.compact
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hm.zero z hz,norm_zero])]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hi,← ofReal_norm] at he
  exact ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _ ) |>.mp he

lemma mixed_l2 (ht : Test W φ) (x : Z) (hw : volume W ≠ ⊤) :
    ‖φ x‖ ≤ Real.sqrt (volume.real W) * ‖(mixed_test ht fourWord).memLp.toLp _‖ := by
  have : IsFiniteMeasure (volume.restrict W) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hw⟩
  apply (mixed_l1 ht x).trans
  have hm := (mixed_test ht fourWord).memLp
  have h1 : MemLp (fun _ : Z => (1:ℝ)) 2 (volume.restrict W) := memLp_const 1
  have hh := (Real.le_norm_self _).trans (norm_inner_le_norm (𝕜:=ℝ) (h1.toLp _) (hm.norm.toLp _))
  rw [L2.inner_def] at hh
  have he : (∫ z in W, ‖mixed fourWord φ z‖) =
      ∫ z in W, ⟪(h1.toLp _ z),hm.norm.toLp _ z⟫ := by
    apply integral_congr_ae
    filter_upwards [h1.coeFn_toLp,hm.norm.coeFn_toLp] with z hz hz'
    rw [hz,hz',Real.inner_apply,one_mul]
  rw [he]
  refine hh.trans_eq ?_
  rw [Lp.norm_toLp,Lp.norm_toLp,Lp.norm_toLp,eLpNorm_const' _ (by norm_num) (by norm_num),eLpNorm_norm (f:=mixed fourWord φ) (hf:=hm.aestronglyMeasurable)]
  simp [ENNReal.toReal_rpow,Real.sqrt_eq_rpow,Measure.real]

#print axioms axis_line
#print axioms four_integral
#print axioms mixed_l2


lemma mixed_smooth (h : ContDiff ℝ ∞ φ) (l : List Idx) : ContDiff ℝ ∞ (mixed l φ) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

lemma mixed_sum {f g : Z → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (l : List Idx) : mixed l (f + g) = mixed l f + mixed l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    simp only [mixed,ih,Pi.add_apply,fderiv_add ((mixed_smooth hf l).differentiable (by simp) x)
      ((mixed_smooth hg l).differentiable (by simp) x),add_apply]

lemma cut_test (hc : Test W χ) (hf : ContDiff ℝ ∞ φ) : Test W (χ * φ) :=
  ⟨hc.smooth.mul hf,hc.compact.mul_right,tsupport_mul_subset_left.trans hc.inside⟩

lemma test_integral (ht : Test W φ) : IntegrableOn (fun x => ‖φ x‖) W :=
  (ht.smooth.continuous.integrable_of_hasCompactSupport ht.compact).norm.restrict

def LocalBudget (W : Set Z) (n : ℕ) (B : ℝ) (f : Z → ℝ) :=
  ∀ l : List Idx, l.length ≤ n →
    IntegrableOn (fun z => ‖mixed l f z‖) W ∧ (∫ z in W, ‖mixed l f z‖) ≤ B

theorem mixed_product (l : List Idx) (hc : Test W χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Z → ℝ), ContDiff ℝ ∞ f → ∀ B : ℝ,
      LocalBudget W l.length B f → (∫ z in W, ‖mixed l (χ * f) z‖) ≤ C * B := by
  induction l using List.reverseRecOn generalizing χ with
  | nil =>
    obtain ⟨M,hM⟩ := hc.compact.exists_bound_of_continuous hc.smooth.continuous
    have hp := (norm_nonneg _).trans (hM 0)
    refine ⟨M,hp,?_⟩
    intro f hf B hb
    obtain ⟨hi,hj⟩ := hb [] le_rfl
    refine (integral_mono (test_integral (cut_test hc hf)) (hi.const_mul M) ?_).trans ?_
    · exact fun z => by
        simp only [Pi.mul_apply,norm_mul]
        exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hj hp
  | append_singleton l i ih =>
    obtain ⟨C,hC,hc'⟩ := ih (hc.partial i)
    obtain ⟨D,hD,hd'⟩ := ih hc
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    intro f hf B hb
    let d := fun z => realGrad f z i
    let e := fun z => realGrad χ z i
    have hd : ContDiff ℝ ∞ d := (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
    have he : ContDiff ℝ ∞ e := (hc.partial i).smooth
    have ha : (fun z => fderiv ℝ (χ * f) z (axis i)) = e * f + χ * d := by
      funext z
      simp [fderiv_mul (hc.smooth.differentiable (by simp) z)
        (hf.differentiable (by simp) z),d,e,realGrad]
      ring
    rw [mixed_add,ha,mixed_sum (f:=e*f) (g:=χ*d) (he.mul hf) (hc.smooth.mul hd),add_mul]
    have h1 := test_integral (mixed_test (cut_test (hc.partial i) hf) l)
    have h2 := test_integral (mixed_test (cut_test hc hd) l)
    have h3 := test_integral (mixed_test (show Test W (e * f + χ * d) by
      rw [← ha]; exact (cut_test hc hf).partial i) l)
    rw [mixed_sum (f:=e*f) (g:=χ*d) (he.mul hf) (hc.smooth.mul hd)] at h3
    refine (integral_mono h3 (h1.add h2) (fun z => norm_add_le _ _)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add h1 h2]
    refine add_le_add (hc' f hf B ?_) (hd' d hd B ?_)
    · exact fun a ha => hb a (by simp; omega)
    intro a ha'
    have h := hb (a ++ [i]) (by simp; omega)
    rwa [mixed_add] at h

theorem cutoff_point (hc : Test W χ) (hp : χ 0 = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Z → ℝ), ContDiff ℝ ∞ f → ∀ B : ℝ,
      LocalBudget W 4 B f → ‖f 0‖ ≤ C * B := by
  obtain ⟨C,hC,h⟩ := mixed_product fourWord hc
  refine ⟨C,hC, fun f hf B hb => ?_⟩
  simpa only [Pi.mul_apply,hp,one_mul] using
    (mixed_l1 (cut_test hc hf) 0).trans (h f hf B hb)

#print axioms mixed_product
#print axioms cutoff_point
end PolarVolumes.LocalLift.Sobolev.Dirichlet
