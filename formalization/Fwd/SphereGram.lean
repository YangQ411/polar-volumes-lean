import Fwd.Round
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.Jacobian
open MeasureTheory Set Metric WithLp
open scoped RealInnerProductSpace Real ContDiff ENNReal Topology
noncomputable section
namespace Fwd.Round
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
abbrev R5 := EuclideanSpace ℝ (Fin 5)
abbrev R6 := WithLp 2 (ℝ × R5)
def frame5 := EuclideanSpace.basisFun (Fin 5) ℝ
def frame6 := (OrthonormalBasis.singleton Unit ℝ).prod frame5

def iso : E ≃ₗᵢ[ℝ] R6 :=
  (stdOrthonormalBasis ℝ E).equiv frame6 (Fintype.equivOfCardEq (by simp [rank]))
def unpack := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ R5
def polar (g : R5 → E) (y : R6) := iso ((unpack y).1 • g (unpack y).2)
def gram5 (g : R5 → E) (x : R5) :=
  Matrix.gram ℝ fun i => fderiv ℝ g x (frame5 i)
def wt (g : R5 → E) (x : R5) := ENNReal.ofReal (Real.sqrt (gram5 g x).det)

theorem tangent0 {g : R5 → E} {x : R5} (hg : DifferentiableAt ℝ g x)
    (hu : ∀ᶠ z in 𝓝 x, ‖g z‖ = 1) (u : R5) : ⟪g x,fderiv ℝ g x u⟫ = 0 := by
  have e : (fun z => ⟪g z,g z⟫) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    filter_upwards [hu] with z hz
    simp [hz]
  have a := e.fderiv_eq (𝕜:=ℝ)
  rw [(hg.hasFDerivAt.inner ℝ hg.hasFDerivAt).fderiv,fderiv_fun_const] at a
  have eq := DFunLike.congr_fun a u
  simp [fderivInnerCLM_apply,real_inner_comm (fderiv ℝ g x u)] at eq
  rw [real_inner_comm]
  exact eq

theorem jac {g : R5 → E} (y : R6)
    (hg : DifferentiableAt ℝ g (unpack y).2) :
    DifferentiableAt ℝ (polar g) y ∧ ∀ v,
    fderiv ℝ (polar g) y v =
    iso ((unpack v).1 • g (unpack y).2 +
      (unpack y).1 • fderiv ℝ g (unpack y).2 (unpack v).2) := by
  have h := iso.toContinuousLinearEquiv.hasFDerivAt.comp y
    ((unpack.hasFDerivAt.fst).smul (hg.hasFDerivAt.comp y unpack.hasFDerivAt.snd))
  refine ⟨h.differentiableAt,fun v => ?_⟩
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  simp [add_comm]

theorem detJac {g : R5 → E} (y : R6)
    (hg : DifferentiableAt ℝ g (unpack y).2)
    (hu : ∀ᶠ z in 𝓝 (unpack y).2, ‖g z‖ = 1)
    (hr : 0 < (unpack y).1) :
    ENNReal.ofReal |(fderiv ℝ (polar g) y).det| =
    ENNReal.ofReal ((unpack y).1^5) * wt g (unpack y).2 := by
  let D := (fderiv ℝ (polar g) y).toLinearMap
  let r := (unpack y).1
  let x := (unpack y).2
  have a (i : Unit) : D (frame6 (Sum.inl i)) = iso (g x) := by
    change fderiv ℝ (polar g) y _ = _
    rw [(jac y hg).2]
    simp [frame6,unpack,x]
  have b (i : Fin 5) : D (frame6 (Sum.inr i)) =
      iso (r • fderiv ℝ g x (frame5 i)) := by
    change fderiv ℝ (polar g) y _ = _
    rw [(jac y hg).2]
    simp [frame6,unpack,r,x]
  have mat : (Matrix.gram ℝ fun i => D (frame6 i)) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (r^2 • gram5 g x) := by
    ext i j
    cases i <;> cases j <;>
      simp only [Matrix.gram_apply,a,b,LinearIsometryEquiv.inner_map_map] <;>
      simp [show ‖g x‖ = 1 from hu.self_of_nhds,
        real_inner_smul_left,real_inner_smul_right,tangent0 hg hu,
        show ∀ u, ⟪fderiv ℝ g x u,g x⟫ = 0 from fun u =>
          (real_inner_comm _ _).trans (tangent0 hg hu u),gram5,x]
    ring
  have hs := D.normDet_sq_eq_det_gram frame6
  rw [mat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_smul,
    Fintype.card_fin, LinearMap.normDet_eq_abs_det] at hs
  have hrr : 0 < r := hr
  have eq : |D.det|^2 = (r^5)^2 * (gram5 g x).det := by
    simpa [show (r^2)^5 = (r^5)^2 by ring] using hs
  have z := congrArg Real.sqrt eq
  rw [Real.sqrt_sq (abs_nonneg _),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)] at z
  change ENNReal.ofReal |D.det| = _
  rw [z, ENNReal.ofReal_mul (by positivity)]
  rfl


set_option maxRecDepth 4096 in
theorem wt_measurable (g : R5 → E) : Measurable (wt g) := by
  have h : Continuous (fun D : R5 →L[ℝ] E =>
      (Matrix.gram ℝ fun i => D (frame5 i)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [Matrix.gram_apply]
    fun_prop
  have m := Real.continuous_sqrt.measurable.comp (h.measurable.comp (measurable_fderiv ℝ g))
  change Measurable (fun x => ENNReal.ofReal ((Real.sqrt ∘
    ((fun D : R5 →L[ℝ] E => (Matrix.gram ℝ fun i => D (frame5 i)).det) ∘ fderiv ℝ g)) x))
  exact m.ennreal_ofReal

open intervalIntegral
theorem sixth :
    (∫⁻ t in Ioo (0:ℝ) 1, ENNReal.ofReal (t^5)) = ENNReal.ofReal (1/6) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal (intervalIntegrable_pow _).1,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  · norm_num [integral_pow]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact pow_nonneg hy.1.le _

theorem area (g : R5 → E) (V : Set R5) (hV : MeasurableSet V)
    (hg : ∀ x ∈ V, DifferentiableAt ℝ g x)
    (hu : ∀ x ∈ V, ∀ᶠ z in 𝓝 x, ‖g z‖ = 1) (hi : InjOn g V) :
    let R := unpack ⁻¹' (Ioo (0:ℝ) 1 ×ˢ V)
    volume (polar g '' R) =
      ENNReal.ofReal (1/6) * ∫⁻ x in V, wt g x := by
  intro R
  have hr : MeasurableSet R := unpack.continuous.measurable (measurableSet_Ioo.prod hV)

  have hin : InjOn (polar g) R := by
    intro x hx y hy e
    have eq : (unpack x).1 • g (unpack x).2 = (unpack y).1 • g (unpack y).2 :=
      iso.injective e
    have r := congrArg norm eq
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs, abs_of_pos hx.1.1,
      abs_of_pos hy.1.1,(hu _ hx.2).self_of_nhds,(hu _ hy.2).self_of_nhds,mul_one,mul_one] at r
    apply unpack.injective
    apply Prod.ext r
    apply hi hx.2 hy.2
    rw [← r] at eq
    exact smul_right_injective E (ne_of_gt hx.1.1) eq
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hr (f':=fderiv ℝ (polar g))
      (fun y hy => (jac y (hg _ hy.2)).1.hasFDerivAt.hasFDerivWithinAt) hin]
  let L := fun p : ℝ × R5 => ENNReal.ofReal (p.1^5) * wt g p.2
  calc
    _ = ∫⁻ y in R, L (unpack y) :=
      setLIntegral_congr_fun hr fun y hy => detJac y (hg _ hy.2) (hu _ hy.2) hy.1.1
    _ = ∫⁻ p in unpack '' R, L p :=
      (WithLp.volume_preserving_ofLp ℝ R5).setLIntegral_comp_emb
        unpack.toHomeomorph.measurableEmbedding L R
    _ = _ := by
      rw [show unpack '' R = Ioo (0:ℝ) 1 ×ˢ V from image_preimage_eq _ unpack.surjective,
        Measure.volume_eq_prod,← Measure.prod_restrict]
      have h : Measurable (fun t : ℝ => ENNReal.ofReal (t^5)) := by fun_prop
      exact (lintegral_prod_mul h.aemeasurable (wt_measurable g).aemeasurable).trans
        (congrArg (· * _) sixth)

open scoped Pointwise
theorem sphereGram (u : R5 → ↥S) (V : Set R5) (hV : MeasurableSet V)
    (hg : ∀ x ∈ V, DifferentiableAt ℝ (Subtype.val ∘ u) x) (hi : InjOn u V)
    (B : Set ↥S) (hB : MeasurableSet B) (h : u '' V = B) :
    (volume : Measure E).toSphere B = ∫⁻ x in V, wt (Subtype.val ∘ u) x := by
  let g : R5 → E := Subtype.val ∘ u
  let R := unpack ⁻¹' (Ioo (0:ℝ) 1 ×ˢ V)
  have hu (x : R5) (_ : x ∈ V) : ∀ᶠ z in 𝓝 x, ‖g z‖ = 1 :=
    Filter.Eventually.of_forall fun z => mem_sphere_zero_iff_norm.mp (u z).property
  have eq : iso.symm ⁻¹' (Ioo (0:ℝ) 1 • Subtype.val '' B) = polar g '' R := by
    rw [← h]
    ext y
    constructor
    · rintro ⟨r,hr,_,⟨_,⟨x,hx,rfl⟩,rfl⟩,hy⟩
      obtain ⟨p,hp⟩ := unpack.surjective (r,x)
      refine ⟨p,show unpack p ∈ _ from hp.symm ▸ (show (r,x) ∈ Ioo (0:ℝ) 1 ×ˢ V from ⟨hr,hx⟩),?_⟩
      unfold polar
      rw [hp]
      exact iso.eq_symm_apply.mp hy
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(unpack p).1,hp.1,_,⟨_,⟨_,hp.2,rfl⟩,rfl⟩,(iso.symm_apply_apply _).symm⟩
  have inj : InjOn g V := fun _ hx _ hy e => hi hx hy (Subtype.ext e)
  rw [Measure.toSphere_apply' volume hB,rank,
    ← iso.symm.measurePreserving.measure_preimage_emb iso.symm.toHomeomorph.measurableEmbedding,
    eq, area g V hV hg hu inj, ← mul_assoc]
  have h6 : (↑(6:ℕ) : ℝ≥0∞) * ENNReal.ofReal (1/6) = 1 := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [h6,one_mul]
#check sphereGram
#print axioms sphereGram
end Fwd.Round
