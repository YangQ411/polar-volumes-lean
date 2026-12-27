import Results.HAtlasGluing
import Results.HAtlasManifold
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral.Intrinsic
open Area Transverse Set Filter Patch Levi Moment
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical
open Levi.Kaehler

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000
variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q R : Patch v)


open scoped Manifold

def MetricGeometry : Prop :=
  letI := Patch.analyticSpace cov
  (∀ (x : target v) (u w : W),
    coneMetric c cov x u w = coneMetric c cov x w u ∧
    (u ≠ 0 → 0 < coneMetric c cov x u u) ∧
    coneMetric c cov x (Complex.I • u) (Complex.I • w) = coneMetric c cov x u w ∧
    coneOmega c cov x ![u,Complex.I • w] = coneMetric c cov x u w) ∧
  (∀ (P : Patch v) (x : target v) (p : x ∈ P.source) (u w : W),
    coneMetric c cov x (frame cov P x p u) (frame cov P x p w) =
      normalizedMetric (c.choose ∘ P.write) (P.read x) u w ∧
    coneOmega c cov x ![frame cov P x p u,frame cov P x p w] =
      normalizedOmega (c.choose ∘ P.write) (P.read x) ![u,w] ∧
    coneDf c cov x (frame cov P x p u) = fderiv ℝ (c.choose ∘ P.write) (P.read x) u) ∧
  (∀ (P Q : Patch v) (x : target v) (p : x ∈ P.source) (q : x ∈ Q.source) u,
    frame cov Q x q (between P Q x u) = frame cov P x p u) ∧
  (∀ (P : Patch v) (t : W) (h : t ∈ cylinder) (u : W),
    (tangentSpaceCastModel 𝓘(ℝ,W) (P.write t))
      (mfderiv 𝓘(ℝ,W) 𝓘(ℝ,W) P.write t ((tangentSpaceCastModel 𝓘(ℝ,W) t).symm u)) =
      frame cov P (P.write t) (P.chart.map_target h) u) ∧
  (∀ (P : Patch v) (t : W), t ∈ cylinder →
    ContDiffAt ℝ ∞ (normalizedMetric (c.choose ∘ P.write)) t ∧
    extDeriv (normalizedOmega (c.choose ∘ P.write)) t = 0)

theorem metric_geometry : MetricGeometry c cov := by
  refine ⟨?_,fun P _ hp => metric_pull c cov P hp,fun P Q _ p q => frame_change cov P Q p q,?_,?_⟩
  · intro x u w
    let P := chosen cov x
    have h : P.read x ∈ cylinder := P.chart.map_source (chosen_mem cov x)
    have hs : ContDiffAt ℝ 2 (c.choose ∘ P.write) (P.read x) :=
      (smooth_potential c P h).of_le (by simp)
    exact ⟨metric_symm hs u w,fun hu => (normalized_positive hs (matrix_pos c P h) u hu).1,
      metric_J hs u w,normalized_compatible hs u w⟩
  · intro P t h u
    have eq := plot_mfderiv cov P id t differentiableAt_id h u
    rw [fderiv_id] at eq
    exact eq
  · intro P t h
    have hs := smooth_potential c P h
    refine ⟨?_,normalized_closed (hs.of_le (by simp))⟩
    have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (c.choose ∘ P.write))) t :=
      (hs.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
    unfold normalizedMetric
    fun_prop

def ConnectionGeometry : Prop :=
  (∀ P : Patch v, ∀ t ∈ cylinder, ∀ u w : W,
    let f := c.choose ∘ P.write
    ∃! b : W, ∀ r : W,
      2 * normalizedMetric f t b r =
        fderiv ℝ (fun s => normalizedMetric f s w r) t u +
        fderiv ℝ (fun s => normalizedMetric f s u r) t w -
        fderiv ℝ (fun s => normalizedMetric f s u w) t r) ∧
  (∀ (P Q : Patch v), ∀ t ∈ P.overlap Q, ∀ u w : W,
    accelerate (c.choose ∘ Q.write) (P.transition Q) t u w =
      (fderiv ℝ (P.transition Q) t) (Christoffel (matrix (c.choose ∘ P.write)) t u w)) ∧
  ∀ (P Q : Patch v), ∀ t ∈ P.overlap Q, ∀ X Y : W → W,
    DifferentiableAt ℝ X t → DifferentiableAt ℝ Y (P.transition Q t) →
    Related P Q t X Y → ∀ u : W,
    let A := P.transition Q
    let D := fderiv ℝ A t
    along (c.choose ∘ Q.write) (D u) Y (A t) =
      D (along (c.choose ∘ P.write) u X t) ∧
    induced (c.choose ∘ Q.write) (eulerMap (Q.velocities z)) (D u) Y (A t) =
      D (induced (c.choose ∘ P.write) (eulerMap (P.velocities z)) u X t)

theorem connection_geometry : ConnectionGeometry c := by
  refine ⟨?_,fun P Q _ h => connection_change c P Q h,fun P Q _ h X Y hx hy hxy u =>
    ⟨along_change c P Q h hx hy hxy u,induced_change c P Q h hx hy hxy u⟩⟩
  intro P t h u w
  have hf : ContDiffAt ℝ 4 (c.choose ∘ P.write) t := (smooth_potential c P h).of_le (by simp)
  exact ⟨_,koszul hf (matrix_pos c P h) u w,koszul_unique hf (matrix_pos c P h) u w⟩

#print axioms metric_geometry
#print axioms connection_geometry

end PolarVolumes.Analytic.LinkIntegral.Intrinsic
