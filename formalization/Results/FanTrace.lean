import Results.NormalPaths
import Results.FanResidual

noncomputable section
namespace PolarVolumes.TraceRef
open Filter Topology Area Gap RealTrace Set Matrix Transverse
open PentagonToric (Vec)
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One trace constant for all admissible potentials and all normal frames
with the same affine labels, without controlling the normalizing matrices. -/
def UniformNormalTrace (v : ι → Vec) (F : Fan ι) (z : Plane) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (f g : Plane → ℝ) (A : Matrix ι I ℝ) (a : ι → ℝ)
    (x : Plane) (p q σ t c : ℝ), Entropy A a g →
    Function.Injective A.mulVec → range (Residual.rows F z).mulVec ⊆ range A.mulVec →
    (∃ y ∈ interior (body v z), ell A a g x = Residual.labels v z y) →
    ContDiff ℝ ∞ f → Positive f → Positive g → Normal f x 1 1 → Normal g x p q →
    0 < p → 0 < q → σ ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 →
    (∀ y, Real.log (determinant f y) =
      (1-σ)*Real.log (determinant g y) - 3*σ*(t*f y + (1-t)*g y)+c) →
    -B*lap f g x ≤ lap f (fun y => Real.log (lap f g y)) x

theorem fan_trace [Nonempty ι] (v : ι → Vec) (F : Fan ι) (z : Plane)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    (hz : z ∈ interior F.body) (hb : Residual.Bounded v F z) :
    UniformNormalTrace v F z := by
  obtain ⟨C,hc,hr⟩ := hb
  refine ⟨6*C, by positivity, ?_⟩
  intro f g A a x p q σ t c eg ha hs hy hf pf pg h d hp hq hσ ht he
  obtain ⟨y,hi,e⟩ := hy
  have hn := Residual.full_rank v F z hv (Transverse.compact F v hv z hz)
  exact normal_paths eg hn ha hs hc.le (by rw [e]; exact (hr y hi).1)
    hf pf pg h d hp hq hσ ht he

omit [Fintype ι] [DecidableEq ι] in
theorem pentagon_trace (z : Plane) (hz : z ∈ interior PentagonGeometry.fan.body) :
    UniformNormalTrace PentagonToric.ray PentagonGeometry.fan z :=
  fan_trace _ _ _ GoodCone.Pentagon.dual_eq hz (Residual.pentagon z hz)

omit [Fintype ι] [DecidableEq ι] in
theorem hexagon_trace (z : Plane) (hz : z ∈ interior HexagonFan.fan.body) :
    UniformNormalTrace HexagonToric.ray HexagonFan.fan z :=
  fan_trace _ _ _ GoodCone.Hexagon.dual_eq hz (Residual.hexagon z hz)

#print axioms pentagon_trace
#print axioms hexagon_trace
end PolarVolumes.TraceRef
