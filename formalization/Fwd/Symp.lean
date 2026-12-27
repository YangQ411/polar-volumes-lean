import Results.HTrialMoment
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

noncomputable section
namespace Fwd.Symp
open PolarVolumes PolarVolumes.Analytic
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory LinkIntegral
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 42000
set_option synthInstance.maxHeartbeats 600000

theorem detJ : LinearMap.det Levi.J.toLinearMap = 1 := by
  change LinearMap.det ((Complex.I • (LinearMap.id : W →ₗ[ℂ] W)).restrictScalars ℝ) = 1
  rw [LinearMap.det_restrictScalars,LinearMap.det_smul,LinearMap.det_id, mul_one,
    map_pow,Algebra.norm_complex_eq]
  simp

variable {k : Type} [Fintype k] [DecidableEq k]

def gram (G : W →L[ℝ] W →L[ℝ] ℝ) (u t : k → W) : Matrix k k ℝ :=
  Matrix.of fun i j => G (u i) (t j)

omit [DecidableEq k] in
theorem change_frame (G : W →L[ℝ] W →L[ℝ] ℝ) (b : Module.Basis k ℝ W) (u t : k → W) :
    gram G u t = (b.toMatrix u)ᵀ * gram G b t := by
  ext i j
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Module.Basis.toMatrix_apply]
  have he := congrArg (fun x : W => G x (t j)) (b.sum_repr (u i))
  simp only [map_sum,sum_apply,map_smul,smul_apply,
    smul_eq_mul] at he
  exact he.symm

def omegaGram (f : W → ℝ) (x : W) (u : k → W) : Matrix k k ℝ :=
  Matrix.of fun i j => normalizedOmega f x ![u i,u j]

theorem density (b : Module.Basis k ℝ W) {f : W → ℝ} {x : W}
    (hf : ContDiffAt ℝ 2 f x) (u : k → W) :
    Real.sqrt (omegaGram f x u).det = Real.sqrt (gram (normalizedMetric f x) u u).det := by
  let G := normalizedMetric f x
  have h : omegaGram f x u = gram (G.comp Levi.J) u u := by
    ext i j
    exact normalized_associated hf _ _
  have hh : gram (G.comp Levi.J) b u = (LinearMap.toMatrix b b Levi.J.toLinearMap)ᵀ *
      gram G b u := by
    have he : LinearMap.toMatrix b b Levi.J.toLinearMap = b.toMatrix (fun i => Levi.J (b i)) := by
      ext i j
      rw [LinearMap.toMatrix_apply,Module.Basis.toMatrix_apply]
      rfl
    rw [he]
    exact change_frame G b (fun i => Levi.J (b i)) u
  rw [h,change_frame _ b u u,hh,change_frame (normalizedMetric f x) b u u,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose (LinearMap.toMatrix _ _ _),
    LinearMap.det_toMatrix,detJ,one_mul,Matrix.det_mul]

omit [DecidableEq k] in
theorem basis_exists (hk : Fintype.card k = 6) : Nonempty (Module.Basis k ℝ W) := by
  exact ⟨(Module.finBasis ℝ W).reindex (Fintype.equivOfCardEq (by
    simp [W, Module.finrank_pi_fintype,Complex.finrank_real_complex,hk]))⟩

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)

theorem chart_density (hk : Fintype.card k = 6) (x : W) (hx : x ∈ cylinder)
    (u : k → W) :
    Real.sqrt (omegaGram (c.choose ∘ P.write) x u).det =
      Real.sqrt (gram (normalizedMetric (c.choose ∘ P.write) x) u u).det :=
  density (basis_exists hk).some ((c.choose_spec.2.2.2.2.2 P _ hx).1.of_le (by simp)) u

theorem log_symplectic (w : W) :
    Real.sqrt (omegaGram (c.choose ∘ P.write) (P.expo w)
      (fun i => fderiv ℂ P.expo w (logFrame i))).det =
      (hessian (cone z S.potential) (logReal w)).det := by
  rw [chart_density c P (by simp) _ (P.expo_torus w 2)]
  exact log_density c P w

#check chart_density
#print axioms chart_density
#check log_symplectic
#print axioms log_symplectic
end Fwd.Symp

