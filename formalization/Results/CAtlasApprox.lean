import Results.CAtlasBalls
import Results.CMoveCacci
import Results.CSpaceApprox
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff
set_option maxHeartbeats 1000000

theorem interior_approx {C : Z → Block} {s : ℝ} (hc : SmoothCoeff (Dball 8) C)
    (hM : ∀ z ∈ Dball 8, ∀ i j, |C z i j| ≤ 2)
    (hel : ∀ z ∈ Dball 8, ∀ v : Idx → ℝ, (1/2:ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (hs : 4*|s| < 1/2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u : Dirichlet.Ambient (Dball 8), Approximable u → WeakEnergy C s u →
      ∃ f : ℕ → Z → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
        (∀ n (l : List Idx), l.length ≤ 3 → ∀ x ∈ Dball 5, ‖mixed l (f n) x‖ ≤ A * ‖u none‖) ∧
        ∀ᵐ x ∂volume.restrict (Dball 5), Tendsto (fun n => f n x) atTop (𝓝 (u none x)) := by
  obtain ⟨χ,ht,h1⟩ := interior_cutoff (Dopen 7) (Dcompact 6) (Dinside (by decide))
  obtain ⟨B,hB,h⟩ := interior_seven (Dopen 8) (Dopen 7) (Dcompact 7) (Dinside (by decide))
    Dstrip hc hM hel hs ht (Dsub (by decide : 6 < 7)) h1
  have hv : volume (Dball 7) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono subset_closure) (Dcompact 7).measure_lt_top).ne
  obtain ⟨K,hK,k⟩ := approx_seven (Dopen 7) hv (Dsub (by decide : 6 < 7)) (Dopen 6)
    (Dcompact 5) (Dinside (by decide))
  refine ⟨K*B,mul_nonneg hK hB,?_⟩
  intro u hu he
  obtain ⟨w,hw,_,hst⟩ := h u hu he
  obtain ⟨f,hf,hh,hg⟩ := k (B*‖u none‖) (w none) hst
  refine ⟨f,hf,?_,?_⟩
  · rw [mul_assoc]
    exact hh
  filter_upwards [hg,ae_mono (Measure.restrict_mono (Dsub (by decide : 5 < 7)) le_rfl) hw]
    with x hx e
  rwa [← e]

#print axioms interior_approx
end PolarVolumes.Schauder.Newton.Affine