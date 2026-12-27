import Results.HTrial
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



def logFrame : Fin 3 ⊕ Fin 3 → W
  | .inl i => Levi.unit i
  | .inr i => (2:ℝ) • (Complex.I • Levi.unit i)

def logGram (w : W) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.of fun i j => normalizedMetric (c.choose ∘ P.write) (P.expo w)
    (fderiv ℂ P.expo w (logFrame i)) (fderiv ℂ P.expo w (logFrame j))

theorem log_blocks (w : W) :
    let B := hessian (cone z S.potential) (logReal w)
    logGram c P w = Matrix.fromBlocks ((1/2:ℝ) • B.transpose) 0 0 ((2:ℝ) • B.transpose) := by
  have he : (c.choose ∘ P.write) ∘ P.expo = cone z S.potential ∘ logReal := by
    funext y
    exact c.choose_spec.2.2.2.2.1 _ _ (P.expo_character y)
  have ht : ContDiffAt ℝ 2 (c.choose ∘ P.write) (P.expo w) :=
    (c.choose_spec.2.2.2.2.2 P _ (P.expo_torus _ 2)).1.of_le (by simp)
  have hf : ContDiffAt ℝ 2 (cone z S.potential ∘ logReal) w := by
    rw [← he]
    exact ht.comp w ((P.expo_analytic w).contDiffAt.restrict_scalars ℝ)
  have h (i j) : logGram c P w i j =
      normalizedMetric (cone z S.potential ∘ logReal) w (logFrame i) (logFrame j) := by
    unfold logGram
    rw [Matrix.of_apply,metric_apply,metric_apply,← he]
    exact congrArg (fun t : ℝ => 2 * t) (L_comp (P.expo_analytic w) ht _ _).symm
  have jj := metric_J hf
  have hd (g : Space → ℝ) (x : Space) : direct g 0 x = 0 := by simp [direct]
  have hz (u : Space) (x : Space) : direct (direct (cone z S.potential) 0) u x = 0 := by
    simp [direct]
  intro B
  ext i j
  rw [h]
  cases i <;> cases j <;>
    simp only [Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,Matrix.smul_apply,Matrix.zero_apply,Matrix.transpose_apply,
      logFrame,map_smul,smul_apply,smul_eq_mul,jj] <;>
    simp only [metric_apply,L,
      real_mixed hf,real_unit,imag_unit,smul_smul,Complex.I_mul_I,neg_one_smul,
      hd,hz,B,hessian,Matrix.of_apply] <;>
    simp [direct,Levi.unit] <;> ring

theorem log_density (w : W) :
    Real.sqrt (logGram c P w).det = (hessian (cone z S.potential) (logReal w)).det := by
  rw [log_blocks, Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul, Matrix.det_smul,Matrix.det_transpose]
  simp only [Fintype.card_fin]
  convert Real.sqrt_sq (positive_det S.second_scaled S.positive_scaled z (logReal w)).le using 2
  ring

#print axioms log_density
end PolarVolumes.Analytic.LinkIntegral
