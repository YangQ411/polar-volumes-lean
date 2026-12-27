import Results.CWeakSubtract
import Results.CWeakClassical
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

variable {α N r d : ℝ} {v source : E → ℝ} {x G : Scalar D}
    {u : ℕ → Z → ℝ} {g : Idx → Scalar D}

theorem bridge (hα : 0 < α) (ho : IsOpen V) (hk : IsCompact (closure V))
    (hV : ∀ z ∈ V, fourEquiv z ∈ ball (0:E) (1/8))
    (hD : IsOpen D) (hc : SmoothCoeff D a) (hs : S.PosDef) (hρ : 0 < ρ)
    (hi : MapsTo (F x₀ S ρ) (closure V) D)
    (h : WeakDiv a g G) (hu : ApproxJet D u (⇑x) (fun i => ⇑(g i)))
    (hG : ∀ᵐ z ∂volume.restrict D, G z + r * x z = source (fourEquiv z) + d)
    (hv : Jet univ α N v)
    (he : ∀ y ∈ ball (0:E) (1/8), lap v y +
        compose (adjusted (transfer a) x₀ S) r f0 f1 f2 (shrink ρ y) (entries v y) =
        ρ^2 * (source (T x₀ S ρ y) + d)) :
    ∃ (R : Ambient V) (w : ℕ → Z → ℝ) (L : Idx → Z → ℝ),
      Represents R (fun z => x (F x₀ S ρ z) - v (fourEquiv z)) L ∧
      ApproxJet V w (fun z => x (F x₀ S ρ z) - v (fourEquiv z)) L ∧
      WeakFirst (R none) (fun i => R (some i)) ∧
      (∀ y : zeroSpace V, value (scaled a x₀ S ρ) (ρ^2*r) R y.val = 0) ∧
      ‖R none‖ ≤ Real.sqrt ((ρ^4*S.det)⁻¹) * ‖x‖ + Real.sqrt (volume.real V) * N := by
  have hi' : MapsTo (F x₀ S ρ) V D := hi.mono_left subset_closure
  obtain ⟨Y,W,hy,hw,hf,hd,hj,hb⟩ := F_lift hs hρ ho hD hi' hc h hu
  have eq : ∀ᵐ z ∂volume.restrict V,
      Sobolev.divergence (scaled a x₀ S ρ) (v ∘ fourEquiv) z + ρ^2*r*v (fourEquiv z) =
      W z + ρ^2*r*Y none z := by
    filter_upwards [F_ae hs hρ ho hD hi' hG,ae_restrict_mem ho.measurableSet,hy.mass,hw]
      with z h1 hz h2 h3
    have h4 : fourEquiv (F x₀ S ρ z) = T x₀ S ρ (fourEquiv z) := by simp [F]
    rw [h4] at h1
    rw [divergence_eq hv hc (hi' hz),he _ (hV z hz),← h1,h2,h3,Function.comp_apply]
    ring
  obtain ⟨R,w,L,hR,hA,hW,hE,hB⟩ := subtract ho hk (scaled_smooth hc hi) (jet_c2 hα hv)
    (fun z => (hv.1 (fourEquiv z) trivial).2.2.1) hy hj hf hd eq
  refine ⟨R,w,L,hR,hA,hW,hE,hB.trans (add_le_add_left ?_ _)⟩
  have hd' := hs.det_pos
  simpa only [Real.sqrt_mul (by positivity : 0 ≤ (ρ^4*S.det)⁻¹),
    Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hb

#print axioms bridge
end PolarVolumes.Schauder.Newton.Affine