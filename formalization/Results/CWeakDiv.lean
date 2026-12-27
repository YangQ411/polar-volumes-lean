import Results.CWeakTest
import Results.CWeakJet
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 180000

variable {V D : Set Z} {a : Z → Block} {S : M} {ρ : ℝ} {x₀ : E}

theorem transfer_div (hs : S.PosDef) (hρ : 0 < ρ) (ho : IsOpen V) (hD : IsOpen D)
    (hi : MapsTo (F x₀ S ρ) V D) (hc : SmoothCoeff D a)
    {g : Idx → Scalar D} {v : Scalar D} (h : WeakDiv a g v)
    {Y : Ambient V} {W : Scalar V}
    (hg : ∀ i, ⇑(Y (some i)) =ᵐ[volume.restrict V] FG x₀ S ρ (fun j => ⇑(g j)) i)
    (hw : ⇑W =ᵐ[volume.restrict V] fun z => ρ^2 * v (F x₀ S ρ z)) :
    WeakDiv (scaled a x₀ S ρ) (fun i => Y (some i)) W := by
  intro θ ht
  rw [← form_integral ho (scaled_smooth hc hi) ht]
  have hd := hs.det_pos
  have eq := restrict_div hD hc (F_test hs hρ x₀ ht) hi.image_subset h
  rw [F_integral hs hρ ho, F_integral hs hρ ho,← mul_neg] at eq
  have he := mul_left_cancel₀ (by positivity : ρ^4 * S.det ≠ 0) eq
  have e := congrArg (fun t : ℝ => ρ^2 * t) he
  rw [mul_neg, ← integral_const_mul, ← integral_const_mul] at e
  refine Eq.trans ?_ (Eq.trans e ?_)
  · apply integral_congr_ae
    filter_upwards [hw] with z hz
    rw [hz, Function.comp_apply,F_left hs hρ x₀ z]
    ring
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr hg] with z hz
  have hy : (fun i => Y (some i) z) =
      changeGrad S ρ (fun i => g i (F x₀ S ρ z)) := funext hz
  rw [hy,F_test_grad hs hρ x₀ ht z,scaled_pair hs]

theorem F_lift (hs : S.PosDef) (hρ : 0 < ρ) (ho : IsOpen V) (hD : IsOpen D)
    (hi : MapsTo (F x₀ S ρ) V D) (hc : SmoothCoeff D a)
    {g : Idx → Scalar D} {x v : Scalar D} {u : ℕ → Z → ℝ} (h : WeakDiv a g v)
    (hu : ApproxJet D u (⇑x) (fun i => ⇑(g i))) :
    ∃ (Y : Ambient V) (W : Scalar V),
      Represents Y (⇑x ∘ F x₀ S ρ) (FG x₀ S ρ (fun i => ⇑(g i))) ∧
      (⇑W =ᵐ[volume.restrict V] fun z => ρ^2 * v (F x₀ S ρ z)) ∧
      WeakFirst (Y none) (fun i => Y (some i)) ∧
      WeakDiv (scaled a x₀ S ρ) (fun i => Y (some i)) W ∧
      ApproxJet V (fun n => u n ∘ F x₀ S ρ) (⇑x ∘ F x₀ S ρ) (FG x₀ S ρ (fun i => ⇑(g i))) ∧
      ‖Y none‖^2 ≤ (ρ^4*S.det)⁻¹ * ‖x‖^2 := by
  have hj := F_jet hs hρ ho hi hu
  obtain ⟨Y,hy,hf⟩ := realize ho hj
  have hw := ((F_L2 hs hρ ho hi (Lp.stronglyMeasurable v) (Lp.memLp v)).1).const_mul (ρ^2)
  refine ⟨Y,hw.toLp _,hy,hw.coeFn_toLp,hf,transfer_div hs hρ ho hD hi hc h hy.grad
    hw.coeFn_toLp,hj,?_⟩
  rw [norm_sq _ hy.mass,norm_sq x (EventuallyEq.rfl : ⇑x =ᵐ[volume.restrict D] ⇑x)]
  exact (F_L2 hs hρ ho hi (Lp.stronglyMeasurable x) (Lp.memLp x)).2

#print axioms F_lift
end PolarVolumes.Schauder.Newton.Affine