import Results.SobolevOrbit
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {K s : Set Plane} {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane}

def rotEquiv (phase : Z) (hp : ∀ i, ‖phase i‖ = 1) : Z ≃ₗ[ℝ] Z where
  toFun := rotate phase
  invFun := rotate (fun i => (phase i)⁻¹)
  left_inv z := funext fun i => inv_mul_cancel_left₀ (show phase i ≠ 0 from
    norm_pos_iff.mp (by rw [hp];norm_num)) _
  right_inv z := funext fun i => mul_inv_cancel_left₀ (show phase i ≠ 0 from
    norm_pos_iff.mp (by rw [hp];norm_num)) _
  map_add' x y := funext fun i => mul_add _ _ _
  map_smul' a x := by
    ext i
    simp [rotate,Complex.real_smul,mul_left_comm]

lemma rotate_ae {P : Z → Prop} {V : Set Z} (hV : MeasurableSet V) (phase : Z)
    (hp : ∀ i, ‖phase i‖ = 1) (hr : ∀ z ∈ V, rotate phase z ∈ V)
    (h : ∀ᵐ z ∂volume.restrict V, P z) :
    ∀ᵐ z ∂volume.restrict V, P (rotate phase z) := by
  let e := rotEquiv phase hp
  have hh : ∀ᵐ z ∂(volume : Measure Z), z ∈ V → P z := (ae_restrict_iff' hV).mp h
  have hm : ∀ᵐ z ∂Measure.map e.toLinearMap volume, z ∈ V → P z := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume e.isUnit_det'.ne_zero]
    exact Measure.ae_smul_measure hh _
  apply (ae_restrict_iff' hV).mpr
  filter_upwards [ae_of_ae_map e.continuous_of_finiteDimensional.measurable.aemeasurable hm]
    with z hz using fun hv => hz (hr z hv)

theorem continuous_invariant (hs : IsOpen s) {f : Plane → ℝ} {u : Z → ℝ}
    (hc : ContinuousOn u (domain T q₀ s))
    (he : u =ᵐ[volume.restrict (domain T q₀ s)] f ∘ liftPoint T q₀)
    (phase : Z) (hp : ∀ i, ‖phase i‖ = 1) :
    EqOn (u ∘ rotate phase) u (domain T q₀ s) := by
  have ho := domain_open T q₀ hs
  have hr : MapsTo (rotate phase) (domain T q₀ s) (domain T q₀ s) :=
    fun z => (rotate_domain T q₀ phase hp z).mpr
  have hcr : Continuous (rotate phase) := (rotEquiv phase hp).continuous_of_finiteDimensional
  apply Measure.eqOn_open_of_ae_eq (μ:=volume) ?_ ho (hc.comp hcr.continuousOn hr) hc
  filter_upwards [rotate_ae ho.measurableSet phase hp (fun z hz => hr hz) he,he] with z h1 h2
  simp only [Function.comp_apply,lift_rotate T q₀ phase hp] at h1 h2 ⊢
  exact h1.trans h2.symm

lemma same_fiber {z w : Z} (he : liftPoint T q₀ z = liftPoint T q₀ w) :
    ∃ phase : Z, (∀ i, ‖phase i‖ = 1) ∧ rotate phase z = w := by
  have h := congrArg (corner T q₀) he
  rw [corner_lift,corner_lift] at h
  have hn (i) : ‖z i‖ = ‖w i‖ := by
    have e : ‖z i‖^2 /4 = ‖w i‖^2 /4 := congrFun h i
    nlinarith [norm_nonneg (z i),norm_nonneg (w i)]
  refine ⟨fun i => if z i = 0 then 1 else w i / z i,?_,?_⟩
  · intro i
    by_cases hx : z i = 0
    · simp [hx]
    simp [hx,← hn i, norm_ne_zero_iff.mpr hx]
  funext i
  by_cases hx : z i = 0
  · have hy : w i = 0 := norm_eq_zero.mp (by rw [← hn,hx,norm_zero])
    simp [rotate,hx,hy]
  simp [rotate,hx]

theorem continuous_fiber (hs : IsOpen s) {f : Plane → ℝ} {u : Z → ℝ}
    (hc : ContinuousOn u (domain T q₀ s))
    (he : u =ᵐ[volume.restrict (domain T q₀ s)] f ∘ liftPoint T q₀)
    {z w : Z} (hz : z ∈ domain T q₀ s) (h : liftPoint T q₀ z = liftPoint T q₀ w) :
    u z = u w := by
  obtain ⟨phase,hp,rfl⟩ := same_fiber h
  exact (continuous_invariant hs hc he phase hp hz).symm

#print axioms continuous_invariant
#print axioms continuous_fiber
end PolarVolumes.LocalLift.Sobolev
