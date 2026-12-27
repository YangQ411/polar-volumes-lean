import Fwd.Symp
import Results.HReebVelocity
import Results.HReebSmooth
import Results.HVolumeMain

noncomputable section
namespace Fwd.Symp
open PolarVolumes PolarVolumes.Analytic
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory LinkIntegral
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 42000
set_option synthInstance.maxHeartbeats 600000


open Dynamics Transfer Flow
open scoped ENNReal

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)


/-- Pairing with a real angular generator, in the Euler convention
μ(X) = ω(E,X)/2. Both vectors belong to the punctured cone chart. -/
def mu (b : Space) (x : W) : ℝ :=
  normalizedOmega (c.choose ∘ P.write) x ![P.eulerField z x,Complex.I • trialField P b x] / 2

theorem mu_eta (b : Space) (x : W) (hx : x ∈ cylinder) :
    mu c P b x = eta (c.choose ∘ P.write) x ![Complex.I • trialField P b x] / 2 := by
  have hs (y : W) (hy : y ∈ cylinder) := (c.choose_spec.2.2.2.2.2 P y hy).1
  rw [mu,normalized_compatible ((hs x hx).of_le (by simp)),
    (P.chart_radial_metric z c.choose hs c.choose_spec.2.2.1 c.choose_spec.2.1 x hx).1,
    eta_eq,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,neg_neg]

theorem mu_gradient (b : Space) (w : W) :
    mu c P b (P.expo w) =
      ReebSlice.pairing b (gradient (cone z S.potential) (logReal w)) := by
  rw [mu_eta c P _ _ (P.expo_torus w 2),trial_moment]
  ring

theorem mu_scale (b : Space) (x : W) (hx : x ∈ cylinder) {r : ℝ} (hr : 0 < r) :
    mu c P b (dilation (P.velocities z) r x) = r^2 * mu c P b x := by
  let A := dilation (P.velocities z) r
  have hs (y : W) (hy : y ∈ cylinder) := (c.choose_spec.2.2.2.2.2 P y hy).1
  have hx' : A x ∈ cylinder := preserves_cylinder (P.velocities z) r hx
  have he : P.eulerField z (A x) = A (P.eulerField z x) := by
    funext i
    simp [A,dilation,eulerField]
    ring
  have ht : trialField P b (A x) = A (trialField P b x) := by
    funext i
    simp [A,dilation,trialField]
    ring
  change mu c P b (A x) = _
  rw [mu,mu,normalized_compatible ((hs _ hx').of_le (by simp)),
    normalized_compatible ((hs _ hx).of_le (by simp)),he,ht,
    metric_homothety _ A _ hs (P.chart_scale z _ c.choose_spec.2.2.1 r hr) hx hx']
  ring

omit [Fintype ι] in
theorem trial_origin (b : Space) (x : W) :
    P.diagonal (compact (flow b (turns 0))) x = x := by
  funext i
  simp [Patch.diagonal,trial_multiplier]

theorem trial_tangent (b : Space) (x : W) (hx : x ∈ cylinder) :
    fderiv ℝ (c.choose ∘ P.write) x (Complex.I • trialField P b x) = 0 := by
  have hs := (c.choose_spec.2.2.2.2.2 P x hx).1
  have h := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (trial_derivative P b x) (trial_origin P b x).symm
  simp only [Function.comp_def,P.write_diagonal (compact_torus _) hx,compact_act,
    c.choose_spec.2.1] at h
  exact h.unique (hasDerivAt_const _ _)

theorem trial_velocity (b : Space) (x : Domain) :
    ∃ u : Domain,
      HasDerivAt (fun t => chartAction c cov hp P P a e a e (flow b (turns t)) x) u 0 ∧
      fderiv ℝ (liftChart c cov hp P a e) x u =
        Complex.I • trialField P b (liftChart c cov hp P a e x) := by
  let L := liftChart c cov hp P a e
  let B := readBack c cov hp P a e
  have ht : Complex.I • trialField P b (L x) ∈ LinearMap.range (fderiv ℝ L x).toLinearMap := by
    rw [lift_tangent]
    exact trial_tangent c P b _ (lift_cyl c cov hp P a e x)
  obtain ⟨u,hu⟩ := ht
  change fderiv ℝ L x u = Complex.I • trialField P b (L x) at hu
  refine ⟨u,?_,hu⟩
  have hs : DifferentiableAt ℝ B (L x) :=
    (back_smooth c cov hp P a e x).differentiableAt (by simp)
  have h := hs.hasFDerivAt.comp_hasDerivAt_of_eq 0 (trial_derivative P b (L x))
    (trial_origin P b (L x)).symm
  have hf := fderiv_comp x hs (lift_diff c cov hp P a e x)
  rw [readBack_lift,fderiv_id] at hf
  have he := DFunLike.congr_fun hf u
  rw [ContinuousLinearMap.comp_apply,hu] at he
  rw [← he] at h
  apply h.congr_of_eventuallyEq
  exact Eventually.of_forall (fun t => chartAction_eq c cov hp P P a e a e _ x)

theorem radial_moment (b : Space) (x : Domain) :
    ∃ u : Domain,
      HasDerivAt (fun t => chartAction c cov hp P P a e a e (flow b (turns t)) x) u 0 ∧
      ∀ r : ℝ, 0 < r → mu c P b (radiusLift c cov hp P a e (r,x)) =
        r^2 * levelEta c cov hp P a e x ![u] / 2 := by
  obtain ⟨u,hu,he⟩ := trial_velocity c cov hp P a e b x
  refine ⟨u,hu,fun r hr => ?_⟩
  have hx := lift_cyl c cov hp P a e x
  change mu c P b (dilation (P.velocities z) r (liftChart c cov hp P a e x)) = _
  rw [mu_scale c P b _ hx hr,mu_eta c P _ _ hx,levelEta_apply,he]
  ring

theorem radial_reeb (x : Domain) {r : ℝ} (hr : 0 < r) :
    mu c P (Comparison.direction z) (radiusLift c cov hp P a e (r,x)) = r^2 / 2 := by
  let y := liftChart c cov hp P a e x
  have hs (t : W) (ht : t ∈ cylinder) := (c.choose_spec.2.2.2.2.2 P t ht).1
  have hy : y ∈ cylinder := lift_cyl c cov hp P a e x
  change mu c P (Comparison.direction z) (dilation (P.velocities z) r y) = _
  rw [mu_scale c P _ y hy hr,mu,normalized_compatible ((hs y hy).of_le (by simp))]
  change r^2 * (normalizedMetric (c.choose ∘ P.write) y
    (P.eulerField z y) (P.eulerField z y) / 2) = _
  rw [(P.chart_radial_metric z c.choose hs c.choose_spec.2.2.1 c.choose_spec.2.1 y hy).2,
    show 2 * c.choose (P.write y) = 1 from lift_unit c cov hp P a e x]
  ring

def positiveOmega (r : ℝ) (x : Domain) :=
  let L := radiusLift c cov hp P a e
  omegaGram (c.choose ∘ P.write) (L (r,x)) (fun i => fderiv ℝ L (r,x) (radialFrame i))

theorem positiveOmega_eq (r : ℝ) (x : Domain) :
    Real.sqrt (positiveOmega c cov hp P a e r x).det =
      Real.sqrt (positiveGram c cov hp P a e r x).det := by
  have hx : radiusLift c cov hp P a e (r,x) ∈ cylinder :=
    preserves_cylinder (P.velocities z) r (lift_cyl c cov hp P a e x)
  exact chart_density c P (k := Fin 1 ⊕ Index) (by simp [Index]) _ hx
    (fun i => fderiv ℝ (radiusLift c cov hp P a e) (r,x) (radialFrame i))

theorem positiveOmega_density {r : ℝ} (hr : 0 < r) (x : Domain) :
    Real.sqrt (positiveOmega c cov hp P a e r x).det =
      r^5 * Real.sqrt (intrinsicGram c cov hp P a e id x).det := by
  rw [positiveOmega_eq, positiveGram_density c cov hp P a e hr]

theorem symplectic_volume (ν : Measure (level c.choose)) [SFinite ν]
    (hν : RiemannianMeasure c cov hp ν)
    {B : Set (target v)} (hB : MeasurableSet B)
    (h : B ⊆ project (Section.potential_data cov c) ⁻¹' (chart c cov hp P a).source) :
    coneMeasure c ν B = ∫⁻ r in Ioi (0:ℝ),
      ∫⁻ x in e '' (chart c cov hp P a '' levelFiber c B r),
        ENNReal.ofReal (Real.sqrt (positiveOmega c cov hp P a e r x).det) := by
  simp_rw [positiveOmega_eq]
  exact positiveVolume_chart c cov hp P a e ν hν hB h

#check mu_gradient
#print axioms mu_gradient
#check radial_moment
#print axioms radial_moment
#check radial_reeb
#print axioms radial_reeb
#check positiveOmega_density
#print axioms positiveOmega_density
#check symplectic_volume
#print axioms symplectic_volume
end Fwd.Symp

