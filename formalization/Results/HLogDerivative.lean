import Results.HLogCover
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



def logBasis : Fin 3 ⊕ Fin 3 → Space × Space
  | .inl i => (axis i,0)
  | .inr i => (0,axis i)

theorem log_differential (s θ : Space) (i : Fin 3 ⊕ Fin 3) :
    HasDerivAt (fun t : ℝ => P.expo (fullLog (s+t • (logBasis i).1) (θ+t • (logBasis i).2)))
      (fderiv ℂ P.expo (fullLog s θ) (logFrame i)) 0 := by
  have eq (t : ℝ) :
      fullLog (s+t • (logBasis i).1) (θ+t • (logBasis i).2) = fullLog s θ + t • logFrame i := by
    funext j
    cases i with
    | inl k | inr k =>
      by_cases h : k = j <;>
        simp [logBasis,logFrame,fullLog,Levi.unit,axis,Pi.single_apply,Complex.real_smul,h,
          eq_comm] <;> ring
  simp_rw [eq]
  have h : HasDerivAt (fun t : ℝ => fullLog s θ + t • logFrame i) (logFrame i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (logFrame i)).const_add (fullLog s θ))
  exact ((P.expo_analytic _).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
    0 h (by simp)

end PolarVolumes.Analytic.LinkIntegral
