import Results.GaussConnection

noncomputable section
namespace PolarVolumes.Analytic.Levi.Kaehler
open Filter Set
open scoped ContDiff Topology Matrix ComplexOrder
variable {z : W} {f : W → ℝ} (A : W →L[ℂ] W)

def tangent (f : W → ℝ) (z : W) := LinearMap.ker (fderiv ℝ f z).toLinearMap

theorem tangent_dim (h : fderiv ℝ f z (A z) = 1) : Module.finrank ℝ (tangent f z) = 5 := by
  let q := (fderiv ℝ f z).toLinearMap
  have hs : Function.Surjective q := by
    intro t
    exact ⟨t • A z,by rw [map_smul,show q (A z) = 1 from h,smul_eq_mul,mul_one]⟩
  have hw : Module.finrank ℝ W = 6 := by simp [W,Module.finrank_pi_fintype,Complex.finrank_real_complex]
  have hq := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,hw] at hq
  change Module.finrank ℝ (LinearMap.ker q) = 5
  omega

def LinkEinstein (f : W → ℝ) (A : W →L[ℂ] W) (z : W) : Prop :=
  ∀ y w : tangent f z, ∃ B : tangent f z →ₗ[ℝ] tangent f z,
    (∀ x : tangent f z, (B x).val =
      induced f A x.val (induced f A y.val (test f A w.val)) z -
      induced f A y.val (induced f A x.val (test f A w.val)) z) ∧
    LinearMap.trace ℝ (tangent f z) B = 4 * normalizedMetric f z y.val w.val

theorem trace_gauss {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : E →ₗ[ℝ] E) (hK : LinearMap.trace ℝ E K = 0) (hd : Module.finrank ℝ E = 5)
    (y : E) (α : E →ₗ[ℝ] ℝ) :
    LinearMap.trace ℝ E (K + α y • LinearMap.id - α.smulRight y) = 4 * α y := by
  rw [map_sub,map_add,map_smul,hK,LinearMap.trace_smulRight,LinearMap.trace_id,hd]
  simp only [smul_eq_mul]
  ring

theorem level_ricci (hf : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ 4 f t)
    (hp : ∀ᶠ t in 𝓝 z, (matrix f t).PosDef)
    (he : ∀ᶠ t in 𝓝 z, ∀ y, normalizedMetric f t (A t) y = fderiv ℝ f t y)
    (hr : ∀ᶠ t in 𝓝 z, fderiv ℝ f t (A t) = 2 * f t) (hz : 2 * f z = 1)
    (ric : ∀ u w, ricci f z u w = 0) : LinkEinstein f A z := by
  intro y w
  let T := tangent f z
  let M := normalizedMetric f z
  let R := curvatureEnd (matrix_smooth hf.self_of_nhds) hp.self_of_nhds y.val w.val
  have hR : ∀ x : W, R x ∈ T := fun x => radial_slot A hf hp he x y.val w.val
  let R' := R.codRestrict T hR
  let α := (M.flip w.val).toLinearMap.comp T.subtype
  let B := R'.comp T.subtype + M y.val w.val • LinearMap.id - α.smulRight y
  refine ⟨B,?_,?_⟩
  · intro x
    rw [gauss A hf hp he hr hz x.property y.property w.property]
    rfl
  have htr : LinearMap.trace ℝ W R = 0 := by
    rw [ricci_trace hf.self_of_nhds hp,ric]
    simp
  have htr' : LinearMap.trace ℝ T (R'.comp T.subtype) = 0 := by
    rw [LinearMap.trace_comp_comm']
    exact htr
  have hd : Module.finrank ℝ T = 5 := tangent_dim A (hr.self_of_nhds.trans hz)
  exact trace_gauss _ htr' hd y α

#print axioms level_ricci
end PolarVolumes.Analytic.Levi.Kaehler
