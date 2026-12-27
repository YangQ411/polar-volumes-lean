import Results.CWeakFlux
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

variable {v : E → ℝ} {α N : ℝ} {z : Z}

theorem divergence_eq (hv : Jet univ α N v) (hc : SmoothCoeff D a)
    (hz : F x₀ S ρ z ∈ D) (r : ℝ) :
    Sobolev.divergence (scaled a x₀ S ρ) (v ∘ fourEquiv) z + ρ^2*r*v (fourEquiv z) =
      lap v (fourEquiv z) + compose (adjusted (transfer a) x₀ S) r f0 f1 f2
        (shrink ρ (fourEquiv z)) (entries v (fourEquiv z)) := by
  let b := adjusted (transfer a) x₀ S
  have hb : smooth b (ρ • fourEquiv z) := adjusted_at hc hz
  have h (i : Fin 4) :
      realGrad (Sobolev.flux (scaled a x₀ S ρ) (v ∘ fourEquiv) (index i)) z (index i) =
      dirD (unit i) (dirD (unit i) v) (fourEquiv z) +
      ∑ j, (b (ρ • fourEquiv z) i j * fderiv ℝ (fderiv ℝ v) (fourEquiv z) (unit i) (unit j) +
        ρ * dirD (unit i) (fun y => b y i j) (ρ • fourEquiv z) * dirD (unit j) v (fourEquiv z)) := by
    rw [eflux_eq hv,transfer_gradient (eflux_deriv hv hb i).1]
    exact (eflux_deriv hv hb i).2
  rw [Sobolev.divergence, ← Equiv.sum_comp index,expanded_apply]
  simp only [h,Finset.sum_add_distrib]
  rw [add_assoc,add_comm _ (ρ^2*r*v (fourEquiv z))]
  rfl

#print axioms divergence_eq
end PolarVolumes.Schauder.Newton.Affine