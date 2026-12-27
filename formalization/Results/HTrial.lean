import Results.HSeed
import Results.Spherical
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



open ReebSlice Comparison Truncation
open scoped ENNReal

/-- Total Hessian mass in logarithmic real coordinates times the volume of a period domain.
The same terminal potential is used at every trial velocity. -/
def trialVolume (z : Plane) (φ : Plane → ℝ) (b : Fin 3 → ℝ) : ℝ :=
  6 * ((hessianMeasure (cone z φ)).prod volume
      ((gradient (cone z φ) ⁻¹' {u | ReebSlice.pairing b u ≤ 1/2}) ×ˢ angles)).toReal

variable [Nonempty ι] (F : Fan ι)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    (hz : z ∈ interior F.body)

include hv hz in
theorem trial_mass (S : Solution (interior (body v z))) (b : Fin 3 → ℝ) :
    trialVolume z S.potential b = 6 * (2*π)^3 * (volume (cut v b)).toReal := by
  let A := {u | ReebSlice.pairing b u ≤ 1/2}
  have hA : MeasurableSet A := by
    apply IsClosed.measurableSet
    apply isClosed_le _ continuous_const
    unfold ReebSlice.pairing
    fun_prop
  have he := gradient_pushforward v F hv S.second_scaled S.positive_scaled
    S.differentiable_potential S.differentiable_grad z hz S.range_grad
  have hm := grad_measurable _ (differentiable_gradient S.second_scaled
    S.differentiable_potential S.differentiable_grad z)
  have e := congrArg (fun μ : Measure (ℝ × Plane) => μ A) he
  change Measure.map _ _ A = Measure.restrict _ _ A at e
  rw [Measure.map_apply hm hA,Measure.restrict_apply hA,inter_comm] at e
  change _ = volume (cut v b) at e
  unfold trialVolume
  rw [Measure.prod_prod,e,ENNReal.toReal_mul,Transverse.angle_volume]
  ring

include hv hz in
theorem trial_unique (S : Solution (interior (body v z)))
    (m : Minimizes v (direction z)) :
    ∀ b ∈ slice v, trialVolume z S.potential (direction z) ≤ trialVolume z S.potential b ∧
      (trialVolume z S.potential (direction z) = trialVolume z S.potential b ↔ b = direction z) := by
  intro b hb
  have fin (u) (hu : u ∈ slice v) : volume (cut v u) ≠ ⊤ := by
    rw [slice_eq F v hv] at hu
    obtain ⟨y,hy,rfl⟩ := hu
    rw [cut_eq F v hv,metric_eq]
    exact (cone_finite F y hy (1/6) (by norm_num)).ne
  rw [trial_mass F hv hz,trial_mass F hv hz,mul_le_mul_iff_right₀ (by positivity : 0 < 6 * (2*π)^3),
    mul_right_inj' (by positivity : (6:ℝ) * (2*π)^3 ≠ 0),
    ENNReal.toReal_le_toReal (fin _ m.1) (fin _ hb),
    ENNReal.toReal_eq_toReal_iff' (fin _ m.1) (fin _ hb)]
  exact m.2 b hb

#print axioms trial_unique
end PolarVolumes.Analytic.LinkIntegral
