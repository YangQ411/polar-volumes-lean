import Extremal.DensityCore
import Geo.ForwardDomain
noncomputable section
open Set MeasureTheory P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open scoped ENNReal Real Matrix ContDiff Classical
namespace Extremal
set_option maxHeartbeats 540000
set_option maxRecDepth 2000
open Geo Geo.Transport Geo.Forward P3A Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped Topology Manifold
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 700000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)

open Matrix
def gram (G : P2Q.Field) (x : Domain) : Matrix Index Index ℝ :=
  Matrix.of fun j l => G x (frame j) (frame l)

include h in
theorem gram_pos (i : J) (x : Domain) : 0 < (gram (g i) x).det :=
  Real.sqrt_pos.mp (h.volume.positiveWeight i (toTarget h i x))

include h in
theorem density_smooth (i : J) : ContDiff ℝ ∞ (Vol.weight (g i)) := by
  exact sqrt_smooth (gram (g i)) (fun j l => h.metric.2.2.1 i _ _) (gram_pos h i)

theorem line_d (x v : Domain) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

theorem along_d (x v : Domain) (f : Domain → ℝ) (hf : ContDiff ℝ ∞ f) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have e := ((hf.differentiable (by simp) (x + (0:ℝ) • v)).hasFDerivAt).comp_hasDerivAt 0
    (line_d x v)
  simpa only [zero_smul,add_zero,Function.comp_def] using e
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def metricMatrix (b₀ : Module.Basis ι ℝ Domain) (G : P2Q.Field) (x : Domain) :=
  Matrix.of fun j l => G x (b₀ j) (b₀ l)
theorem density_aux (b₀ : Module.Basis ι ℝ Domain) (G : P2Q.Field)
    (hs : ∀ u w, ContDiff ℝ ∞ (fun y => G y u w))
    (pos : ∀ x, 0 < (metricMatrix b₀ G x).det)
    (x v : Domain) (C : Domain →L[ℝ] Domain)
    (he : ∀ w z, fderiv ℝ (fun y => G y w z) x v =
      G x (C w) z + G x w (C z)) :
    fderiv ℝ (fun y => Real.sqrt (metricMatrix b₀ G y).det) x v =
      Real.sqrt (metricMatrix b₀ G x).det * LinearMap.trace ℝ Domain C.toLinearMap := by
  let B := LinearMap.toMatrix b₀ b₀ C.toLinearMap
  let A := metricMatrix b₀ G x
  let F := fun t : ℝ => metricMatrix b₀ G (x + t • v)
  have hF : F 0 = A := by simp [F,A]
  have hh (j l) : HasDerivAt (fun t => F t j l) ((Bᵀ * A + A * B) j l) 0 := by
    have e := along_d x v _ (hs (b₀ j) (b₀ l))
    rw [he] at e
    have eq : G x (C (b₀ j)) (b₀ l) + G x (b₀ j) (C (b₀ l)) =
        (Bᵀ * A + A * B) j l := by
      rw [← b₀.sum_repr (C (b₀ j)),← b₀.sum_repr (C (b₀ l))]
      simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
        Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,B,LinearMap.toMatrix_apply,
        ContinuousLinearMap.coe_coe,A,metricMatrix,Matrix.of_apply]
      simp only [mul_comm]
    rw [eq] at e
    exact e
  have e := (along_d x v _ (sqrt_smooth (metricMatrix b₀ G) (fun a b => hs _ _) pos)).unique
    (sqrt_path F A B hF (pos x) hh)
  rw [LinearMap.trace_eq_matrix_trace ℝ b₀]
  exact e
end

include h in
theorem density_trace (i : J) (x v : Domain) (C : Domain →L[ℝ] Domain)
    (he : ∀ w z, fderiv ℝ (fun y => g i y w z) x v =
      g i x (C w) z + g i x w (C z)) :
    fderiv ℝ (Vol.weight (g i)) x v =
      Vol.weight (g i) x * LinearMap.trace ℝ Domain C.toLinearMap := by
  exact density_aux frame (g i) (h.metric.2.2.1 i) (gram_pos h i) x v C he
end Extremal