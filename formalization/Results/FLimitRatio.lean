import Results.FLimitShift
import Results.ERebuildMain
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀)
    (H : Genuine v z A)


/-- A prescribed ratio bounded away from zero in the primal variables
bounds the Jacobian of the transported map up to the closed body. -/
theorem transport_positive {K : Set Plane} {f : Plane → ℝ} {p Y : Plane → Plane}
    (B : Target K) (P : Primal K f p)
    (hY : ∀ x ∈ K, ContDiffAt ℝ ∞ Y x) (m : ℝ) (hm : 0 < m)
    (he : ∀ x, m ≤ jacobian (Y ∘ p) x / jacobian p x) :
    ∀ q ∈ K, 0 < jacobian Y q := by
  intro q hq
  have : (𝓝[interior K] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [Seeley.interior_dense B]; exact hq)
  have h : ContinuousAt (jacobian Y) q := ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hY q hq).fderiv_right (m:=0) (by simp)).continuousAt
  refine hm.trans_le (ge_of_tendsto (h.continuousWithinAt (s:=interior K)) ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← P.image B] at hz
  obtain ⟨x,rfl⟩ := hz
  have e := he x
  have hx : p x ∈ K := interior_subset (by rw [← P.image B]; exact mem_range_self _)
  rwa [jacobian_comp_at (P.jac x) ((hY _ hx).differentiableAt (by simp)),
    mul_div_cancel_right₀ _ (P.det_pos _).ne'] at e

include T in
theorem ratio_margin (t c : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ Real.exp (t * ricci φ₀ p₀ x + c) := by
  obtain ⟨_,P,hP,_⟩ := T.first
  refine ⟨Real.exp (- (|t| * P) + c),Real.exp_pos _,fun x => Real.exp_le_exp.mpr ?_⟩
  have hm := mul_le_mul_of_nonneg_left (hP x) (abs_nonneg t)
  rw [← abs_mul] at hm
  linarith [(abs_le.mp hm).1]

include hv in
theorem moved_gradient
    (k : Plane → Plane)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
    (b : ℝ) {w : Plane → ℝ} (hw : ContDiff ℝ ∞ w) (x : Plane) :
    HasFDerivAt (fun t => U.ψ t - b + w (U.q t))
      (cot (move (baseFlux (invM v F z k) w) (U.q x))) x := by
  have he : fderiv ℝ U.g (U.q x) = Weight.M v F z (fderiv ℝ k) (U.q x) := by
    rw [hU,Weight.hessian v F z k hv dk _ (U.mem x)]
  rw [move,baseFlux,label_inverse v F z hv k hd _ (U.mem x),← he,
    entries,Weight.inverse_legendre,LinearMap.toMatrix'_mulVec]
  exact gradient_increment (U.primal.shift b) _ x (hw.differentiable (by simp) _)

#print axioms transport_positive
#print axioms ratio_margin
#print axioms moved_gradient
end PolarVolumes.LocalLift
