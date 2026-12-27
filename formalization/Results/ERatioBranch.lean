import Results.EPathCore
noncomputable section
namespace PolarVolumes.Lifted
open Filter
open scoped Topology ContDiff
set_option maxHeartbeats 700000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

def flowData (D : ℝ × X × ℝ → Y × ℝ)
    (n : X →L[ℝ] ℝ) (g : Y)
    (B : (X × ℝ) ≃L[ℝ] (Y × ℝ))
    (u : ℝ → X × ℝ) : Prop :=
  D 0 = 0 ∧ (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ D z) ∧
    (fderiv ℝ D 0 ∘L ContinuousLinearMap.inr ℝ ℝ (X × ℝ)) =
      B.toContinuousLinearMap ∧
    u 0 = 0 ∧ ContinuousAt u 0 ∧ HasDerivAt u (B.symm (-g,0)) 0 ∧
    (∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ u t ∧ D (t,u t) = 0 ∧ n (u t).1 = 0) ∧
    ∀ᶠ z in 𝓝 (0:ℝ × X × ℝ), D z = 0 ↔ u z.1 = z.2


theorem flow_data (L : X →L[ℝ] Y) (D : X → Y) (i : X →L[ℝ] Y)
    (n : X →L[ℝ] ℝ) (a b : Y) (r s : ℝ)
    (hd : D 0 = 0 ∧ (∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ D u) ∧ HasFDerivAt D L 0)
    (B : (X × ℝ) ≃L[ℝ] (Y × ℝ))
    (hb : ∀ u d, B (u,d) = (L u + r • i u - d • a,n u)) :
    ∃ u, flowData (pathResidual D i n a b r s) n b B u := by
  obtain ⟨h0,hs,hd',u,hu⟩ := ratio_branch L D i n a b r s hd B hb
  exact ⟨u,h0,hs,hd',hu⟩

#print axioms flow_data
end PolarVolumes.Lifted
