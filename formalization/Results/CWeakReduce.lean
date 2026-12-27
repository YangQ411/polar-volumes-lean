import Results.CWeakAverage
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Rotation
open Area MeasureTheory Set Filter Metric TopologicalSpace Dirichlet
open scoped Topology ContDiff Matrix
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000

variable {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {s : Set Plane} {θ : Z → ℝ}

def pairing {V : Set Z} (C : Z → Block) (g : Idx → Scalar V) (θ : Z → ℝ) :=
  -∑ i, ∑ j, ∫ z in V, (realGrad θ z i * C z i j) * g j z

lemma approx_div {V : Set Z} {C : Z → Block} (ho : IsOpen V) (hC : SmoothCoeff V C)
    {u : ℕ → Z → ℝ} {f : Z → ℝ} {g : Idx → Scalar V}
    (hu : ApproxJet V u f (fun i => ⇑(g i))) {θ : Z → ℝ} (ht : Test V θ) :
    Tendsto (fun n => ∫ z in V, θ z * divergence C (u n) z) atTop
      (𝓝 (pairing C g θ)) := by
  have hh : Tendsto (fun n => ∑ i, ∑ j, ∫ z in V,
      (realGrad θ z i * C z i j) * realGrad (u n) z j) atTop
      (𝓝 (∑ i, ∑ j, ∫ z in V, (realGrad θ z i * C z i j) * g j z)) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have hc : ContinuousOn (fun z => C z i j) V :=
      fun z hz => (hC z hz i j).continuousAt.continuousWithinAt
    obtain ⟨m,x,hm,hx,h⟩ := hu.grad j
    rw [show g j = x from (Lp.ext hx).symm]
    exact integral_limit h hm ((ht.partial i).mem hc ho)
  exact hh.neg.congr' (Eventually.of_forall fun n => (smooth_div hC ho (hu.smooth n) ht).symm)

lemma avg_pair (hs : IsOpen s) {C : Z → Block} (hC : SmoothCoeff (domain T q₀ s) C)
    {u : ℕ → Z → ℝ} {f : Z → ℝ} {g : Idx → Scalar (domain T q₀ s)}
    (hu : ApproxJet (domain T q₀ s) u f (fun i => ⇑(g i)))
    (hr : ∀ n, ∃ a : Plane → ℝ, divergence C (u n) =ᵐ[volume.restrict (domain T q₀ s)]
      a ∘ liftPoint T q₀) (ht : Test (domain T q₀ s) θ) :
    pairing C g (avg θ) = pairing C g θ := by
  have ho := domain_open T q₀ hs
  refine tendsto_nhds_unique (approx_div ho hC hu (avg_test ht))
    ((approx_div ho hC hu ht).congr' (Eventually.of_forall fun n => ?_))
  obtain ⟨b,hb⟩ := hr n
  have hc : ContinuousOn (divergence C (u n)) (domain T q₀ s) := by
    unfold divergence
    refine continuousOn_finsetSum _ fun i _ z hz => ?_
    exact ((((flux_smooth hC (hu.smooth n) i z hz).fderiv_right (m:=1) (by simp)).clm_apply
      (contDiffAt_const (c:=axis i))).continuousAt.continuousWithinAt)
  exact (avg_integral hs ht hb (hc.aestronglyMeasurable ho.measurableSet)
    (ht.mul_integrable hc).integrableOn).symm

theorem reduce (hs : IsOpen s) {C : Z → Block} (hC : SmoothCoeff (domain T q₀ s) C)
    {u : ℕ → Z → ℝ} {f : Z → ℝ} {g : Idx → Scalar (domain T q₀ s)}
    (hu : ApproxJet (domain T q₀ s) u f (fun i => ⇑(g i)))
    (hr : ∀ n, ∃ a : Plane → ℝ, divergence C (u n) =ᵐ[volume.restrict (domain T q₀ s)]
      a ∘ liftPoint T q₀) {G : Scalar (domain T q₀ s)} {b : Plane → ℝ}
    (hb : ⇑G =ᵐ[volume.restrict (domain T q₀ s)] b ∘ liftPoint T q₀)
    (hw : ∀ θ, Test (domain T q₀ s) θ →
      (∫ z in domain T q₀ s, avg θ z * G z) = pairing C g (avg θ)) : WeakDiv C g G := by
  intro ψ hp
  change _ = pairing C g ψ
  rw [← avg_pair hs hC hu hr hp,← hw ψ hp]
  exact (avg_integral hs hp hb (Lp.memLp G).aestronglyMeasurable
    (hp.memLp.integrable_mul (Lp.memLp G))).symm

#print axioms reduce
end PolarVolumes.LocalLift.Sobolev.Rotation