import Results.FanTrace

noncomputable section
namespace PolarVolumes.TraceRef
open Area Gap RealTrace Set Matrix Transverse
open PentagonToric (Vec)
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def GlobalTrace (v : ι → Vec) (F : Fan ι) (z : Plane) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (f g : Plane → ℝ) (a : ι → ℝ) (σ t c : ℝ),
    Entropy (Residual.rows F z) a g →
    (∀ x, ∃ y ∈ interior (body v z), ell (Residual.rows F z) a g x = Residual.labels v z y) →
    ContDiff ℝ ∞ f → Positive f → Positive g →
    σ ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
    (∀ y, Real.log (determinant f y) =
      (1-σ)*Real.log (determinant g y) - 3*σ*(t*f y + (1-t)*g y)+c) →
    ∀ x, -B*lap f g x ≤ lap f (fun y => Real.log (lap f g y)) x

end PolarVolumes.TraceRef
