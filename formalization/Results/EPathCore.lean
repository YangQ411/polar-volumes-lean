import Results.EPathBranch
import Results.ELogPath
noncomputable section
namespace PolarVolumes.Lifted
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxSize 14000
set_option maxHeartbeats 700000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem ratio_branch (L : X →L[ℝ] Y) (D : X → Y) (i : X →L[ℝ] Y)
    (n : X →L[ℝ] ℝ) (a b : Y) (r s : ℝ)
    (hd : D 0 = 0 ∧ (∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ D u) ∧ HasFDerivAt D L 0)
    (B : (X × ℝ) ≃L[ℝ] (Y × ℝ))
    (hb : ∀ u d, B (u,d) = (L u + r • i u - d • a,n u)) :
    let F := pathResidual D i n a b r s
    F 0 = 0 ∧ (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ F z) ∧
    (fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ ℝ (X × ℝ)) =
      B.toContinuousLinearMap ∧
    ∃ u : ℝ → X × ℝ, u 0 = 0 ∧ ContinuousAt u 0 ∧
      HasDerivAt u (B.symm (-b,0)) 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ u t ∧ F (t,u t) = 0 ∧ n (u t).1 = 0) ∧
      ∀ᶠ z in 𝓝 (0:ℝ × X × ℝ), F z = 0 ↔ u z.1 = z.2 := by
  intro F
  have hc := pathResidual_branch D L i n a b r s hd.1 hd.2.1 hd.2.2 B hb
  exact ⟨hc.1,pathResidual_smooth D i n a b r s hd.2.1,hc.2⟩

#print axioms ratio_branch
end PolarVolumes.Lifted
