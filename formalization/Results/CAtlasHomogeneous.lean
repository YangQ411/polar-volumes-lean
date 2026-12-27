import Results.CAtlasApprox
import Results.CAtlasClassical
import Results.CMoveBounds
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff
set_option maxHeartbeats 1100000

/-- Pointwise classical representatives and a uniform second-jet estimate
for homogeneous weak data. Only a first-jet limit is used. -/
theorem homogeneous_jet {C : Z → Block} {s α : ℝ} (ha : 0 < α) (hl : α < 1)
    (hc : SmoothCoeff (Dball 8) C)
    (hM : ∀ z ∈ Dball 8, ∀ i j, |C z i j| ≤ 2)
    (hel : ∀ z ∈ Dball 8, ∀ v : Idx → ℝ, (1/2:ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (hs : 4*|s| < 1/2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : Dirichlet.Ambient (Dball 8), Approximable u → WeakEnergy C s u →
      ∃ f : Z → ℝ, Jet (Dball 5) α (A * ‖u none‖) f ∧
        f =ᵐ[volume.restrict (Dball 5)] ⇑(u none) := by
  obtain ⟨B,hB,h⟩ := interior_approx hc hM hel hs
  refine ⟨gapFactor α 1 * (64 * B),mul_nonneg (zero_le_one.trans (gap_ge zero_lt_one α))
    (by positivity),?_⟩
  intro u hu he
  obtain ⟨f,hf,hm,ht⟩ := h u hu he
  have c (n) := mixed_control (Dconvex 5) (hf n) (mul_nonneg hB (norm_nonneg (u none))) (hm n)
  rw [mul_assoc,mul_assoc]
  exact smooth_limit (Dopen 5) ha hl (by positivity) hf
    (fun n => (c n).2.1) (fun n => (c n).2.2.1) (fun n => (c n).2.2.2) ht

#print axioms homogeneous_jet
end PolarVolumes.Schauder.Newton.Affine