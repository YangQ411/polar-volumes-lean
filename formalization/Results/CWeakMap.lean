import Results.NormalizeTransfer
import Results.AffineEquation
import Results.HomogeneousBridge
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 180000

def F (x₀ : E) (S : M) (ρ : ℝ) (z : Z) := fourEquiv.symm (T x₀ S ρ (fourEquiv z))
def back (x₀ : E) (S : M) (ρ : ℝ) (z : Z) := fourEquiv.symm (inv x₀ S ρ (fourEquiv z))
def scaled (a : Z → Block) (x₀ : E) (S : M) (ρ : ℝ) (z : Z) : Block :=
  (1 + adjusted (transfer a) x₀ S (ρ • fourEquiv z)).submatrix index.symm index.symm

def DF (S : M) (ρ : ℝ) : Z →L[ℝ] Z :=
  fourEquiv.symm.toContinuousLinearMap.comp ((ρ • lin S).comp fourEquiv.toContinuousLinearMap)

variable {V D : Set Z} {a : Z → Block} {S : M} {ρ : ℝ} {x₀ : E}

theorem F_smooth (x₀ : E) (S : M) (ρ : ℝ) : ContDiff ℝ ∞ (F x₀ S ρ) := by
  have ht : ContDiff ℝ ∞ (T x₀ S ρ) := contDiff_const.add
    ((lin S).contDiff.comp ((contDiff_const (c:=ρ)).smul contDiff_id))
  exact fourEquiv.symm.contDiff.comp (ht.comp fourEquiv.contDiff)

theorem F_deriv (x₀ : E) (S : M) (ρ : ℝ) (z : Z) :
    HasFDerivAt (F x₀ S ρ) (DF S ρ) z :=
  fourEquiv.symm.hasFDerivAt.comp z
    ((derivative x₀ (fourEquiv z) S ρ).comp z fourEquiv.hasFDerivAt)

theorem F_det (S : M) (ρ : ℝ) : (DF S ρ).det = ρ^4 * S.det := by
  exact (LinearMap.det_conj (ρ • (lin S).toLinearMap) fourEquiv.symm.toLinearEquiv).trans (jac S ρ)

theorem F_left (hs : S.PosDef) (hρ : 0 < ρ) (x₀ : E) :
    Function.LeftInverse (back x₀ S ρ) (F x₀ S ρ) := by
  intro z
  simp [back,F,inv_T hs hρ]

theorem F_right (hs : S.PosDef) (hρ : 0 < ρ) (x₀ : E) :
    Function.RightInverse (back x₀ S ρ) (F x₀ S ρ) := by
  intro z
  simp [back,F,T_inv hs hρ]

theorem F_col (S : M) (ρ : ℝ) (i j : Idx) :
    realVec (DF S ρ (axis i)) j = ρ * S (index.symm j) (index.symm i) := by
  obtain ⟨i,rfl⟩ := index.surjective i
  obtain ⟨j,rfl⟩ := index.surjective j
  rw [← transfer_apply]
  simp [DF,transfer_axis,column]

def changeGrad (S : M) (ρ : ℝ) (g : Idx → ℝ) (i : Idx) :=
  ∑ j, (ρ * S (index.symm j) (index.symm i)) * g j

theorem F_grad {f : Z → ℝ} {z : Z} (hf : DifferentiableAt ℝ f (F x₀ S ρ z)) :
    realGrad (f ∘ F x₀ S ρ) z = changeGrad S ρ (realGrad f (F x₀ S ρ z)) := by
  funext i
  simp only [realGrad,fderiv_comp z hf (F_deriv x₀ S ρ z).differentiableAt,
    (F_deriv x₀ S ρ z).fderiv,ContinuousLinearMap.comp_apply]
  rw [decompose (DF S ρ (axis i)), map_sum]
  simp [F_col,changeGrad,realGrad]

#print axioms F_grad
#print axioms F_det
end PolarVolumes.Schauder.Newton.Affine