import Results.FMetricRelation
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 980000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000


namespace Expo
open OpenPath
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z)) (b : ℝ)


theorem block_controls_II (a : LiftDomain v z s) (hs : IsOpen s) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun t => U.ψ t - b
    ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      Primal (body v z) f p → Equation f φ₀ p U.q t c → ContDiff ℝ ∞ f →
      ∀ w : Plane → ℝ, ContDiff ℝ ∞ w → (∀ x, w (U.q x) = f x - φ₀ x) →
      ∀ M D B K : ℝ, Input.Control f φ₀ p U.q c M D → Gap.Trace.Estimate f φ₀ B K →
      ∀ x ∈ closure (domain a.T a.q₀ s),
        let G := basic a F 0 0 b x
        let H := chartBlock a F b w x
        (1 / B) * G.a ≤ H.a ∧ Real.exp (-(2*D)) * determinant G ≤ determinant H ∧
        blockTrace H ≤ K * B * blockTrace G ∧
        determinant H = Real.exp (refRicci a F b x - 3*t*pull a w x + c) * determinant G ∧
        |pull a w x| ≤ M := by
  intro U φ₀ t c f p P hp hf w hw he M D B K hc hE
  let G := basic a F 0 0 b
  let H := chartBlock a F b w
  let L := domain a.T a.q₀ s
  have hG (x : Z) (hx : x ∈ closure L) : SmoothBlock G x :=
    basic_smooth hv _ _ dh dk hd b a x (a.valid hx) U rfl
  have hH (x : Z) (hx : x ∈ closure L) : SmoothBlock H x :=
    actual_smooth (genuine hv dk hd U rfl a (a.valid hx))
      ((base_smooth hv a _ _ dh dk b x (a.valid hx)).add (pull_smooth a hw).contDiffAt)
  have hρ : ContinuousOn (refRicci a F b) (closure L) :=
    fun x hx => (refRicci_smooth dh dk hd b a (a.valid hx)).continuousAt.continuousWithinAt
  have hi (x : Z) (hx : x ∈ L) (hy : liftPoint a.T a.q₀ x ∈ interior (body v z)) :
      (1/B) * (G x).a ≤ (H x).a ∧
      Real.exp (-(2*D)) * determinant (G x) ≤ determinant (H x) ∧
      blockTrace (H x) ≤ K*B * blockTrace (G x) ∧
      determinant (H x) = Real.exp (refRicci a F b x - 3*t*pull a w x + c) * determinant (G x) ∧
      |pull a w x| ≤ M := by
    let X := translate a.T (tau (coordinate a F x))
    obtain ⟨hu,hr,_⟩ := refRicci_relation height hv dh dk hd hk b a x hy
    have h0 : G x = complexHess (model a.T a.q₀ φ₀) (coordinate a F x) :=
      basic_interior hv _ _ dh dk hd height hk b a x (a.valid (subset_closure hx)) hy
    have h1 : H x = complexHess (model a.T a.q₀ f) (coordinate a F x) :=
      block_relation height hv dh dk hd hk b a x (a.valid (subset_closure hx)) hy f w hw he
    have hw' : ∀ i, 0 < ‖coordinate a F x i‖^2 := (dual_relation hv a 0 x hy).2
    have P₀ : Primal (body v z) φ₀ U.q := U.primal.shift b
    have h := compare_chart a.T a.q₀ hw' hf P (TraceRef.smooth_primal U P₀) P₀ hE
    dsimp only at h
    rw [← h0,← h1] at h
    have hdet : 0 < determinant (G x) :=
      (basic_closed hv _ _ dh dk hd height hk b a hs x (subset_closure hx)).2.2
    refine ⟨h.1,?_,h.2.1,?_,?_⟩
    · rw [h.2.2]
      exact mul_le_mul_of_nonneg_right (hc.2 X).2.1 hdet.le
    · have hwx : pull a w x = f X - φ₀ X := by
        change w (liftPoint a.T a.q₀ x) = _
        rw [← hu]; exact he X
      have heq : Real.log (jacobian p X / jacobian U.q X) = ricci φ₀ U.q X - 3*t*(f X - φ₀ X) + c := hp X
      rw [h.2.2,hr,hwx,← heq,Real.exp_log (div_pos (P.det_pos _) (P₀.det_pos _))]
    · change |w (liftPoint a.T a.q₀ x)| ≤ M
      rw [← hu,he]
      exact (hc.2 X).1
  have dg : ContinuousOn (fun x => determinant (G x)) (closure L) :=
    fun x hx => (hG x hx).det.continuousAt.continuousWithinAt
  have dH : ContinuousOn (fun x => determinant (H x)) (closure L) :=
    fun x hx => (hH x hx).det.continuousAt.continuousWithinAt
  intro x hx
  refine ⟨control_closure a hs U (fun x => (1/B)*(G x).a) (fun x => (H x).a)
    (continuousOn_const.mul (fun y hy => (hG y hy).1.continuousAt.continuousWithinAt))
    (fun y hy => (hH y hy).1.continuousAt.continuousWithinAt)
    (fun y hy h => (hi y hy h).1) x hx,
    control_closure a hs U _ _ (continuousOn_const.mul dg) dH
      (fun y hy h => (hi y hy h).2.1) x hx,
    control_closure a hs U (fun x => blockTrace (H x)) (fun x => K*B*blockTrace (G x))
      (fun y hy => (hH y hy).trace.continuousAt.continuousWithinAt)
      (continuousOn_const.mul (fun y hy => (hG y hy).trace.continuousAt.continuousWithinAt))
      (fun y hy h => (hi y hy h).2.2.1) x hx,
    from_interior a hs U _ _ dH
      ((Real.continuous_exp.comp_continuousOn ((hρ.sub (continuousOn_const.mul (pull_smooth a hw).continuous.continuousOn)).add continuousOn_const)).mul dg)
      (fun y hy h => (hi y hy h).2.2.2.1) hx,
    control_closure a hs U _ _ (pull_smooth a hw).continuous.abs.continuousOn continuousOn_const
      (fun y hy h => (hi y hy h).2.2.2.2) x hx⟩

#print axioms block_controls_II
end Expo
end PolarVolumes.LocalLift
