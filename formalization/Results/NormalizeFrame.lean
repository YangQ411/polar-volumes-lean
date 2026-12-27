import Results.NewtonProfile
import Mathlib.Analysis.Matrix.Order
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open Set Metric Filter
open scoped Topology ContDiff
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 2800000
open scoped MatrixOrder Matrix

abbrev M := Matrix (Fin 4) (Fin 4) ℝ
def lin (S : M) : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜:=ℝ) S
def chart (x₀ : E) (S : M) (y : E) : E := x₀ + lin S y
def adjusted (a : E → M) (x₀ : E) (S : M) (y : E) : M :=
  S⁻¹ * a (chart x₀ S y) * S⁻¹ - 1
def smooth (a : E → M) (x₀ : E) : Prop :=
  ∀ i j, ContDiffAt ℝ ∞ (fun y => a y i j) x₀

lemma root (a : M) (ha : a.PosDef) :
    ∃ S : M, S.PosDef ∧ S * S = a ∧ (S⁻¹).PosDef ∧
    S⁻¹ * a * S⁻¹ = 1 ∧ 0 < S.det := by
  let S := CFC.sqrt a
  have hp : S.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp ha.isStrictlyPositive.sqrt
  have hs : S * S = a := CFC.sqrt_mul_sqrt_self a ha.posSemidef.nonneg
  have hu := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  refine ⟨S,hp,hs,hp.inv,?_,hp.det_pos⟩
  rw [← hs,← mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul,Matrix.mul_nonsing_inv _ hu]

lemma adjusted_zero {a : E → M} {x₀ : E} {S : M}
    (he : S⁻¹ * a x₀ * S⁻¹ = 1) : adjusted a x₀ S 0 = 0 := by
  simp [adjusted,chart,he]

lemma adjusted_smooth {a : E → M} {x₀ : E} (ha : smooth a x₀) (S : M) :
    smooth (adjusted a x₀ S) 0 := by
  have hh : ContDiff ℝ ∞ (chart x₀ S) := contDiff_const.add (lin S).contDiff
  intro i j
  simp only [adjusted,Matrix.sub_apply,Matrix.mul_apply]
  refine ContDiffAt.sub (ContDiffAt.sum fun k _ => ContDiffAt.mul
    (ContDiffAt.sum fun l _ => contDiffAt_const.mul ?_) contDiffAt_const) contDiffAt_const
  have hk : ContDiffAt ℝ ∞ (fun y => a y l k) (chart x₀ S 0) := by
    simpa [chart] using ha l k
  exact hk.comp 0 hh.contDiffAt

#print axioms root
#print axioms adjusted_smooth
end PolarVolumes.Schauder.Newton.Affine
