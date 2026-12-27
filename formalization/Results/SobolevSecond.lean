import Results.SobolevDiv
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Matrix Idx Idx ℝ} {u θ : Z → ℝ}

def part (i : Idx) (u : Z → ℝ) (z : Z) := realGrad u z i

lemma part_smooth {f : Z → ℝ} {z : Z} (hf : ContDiffAt ℝ ∞ f z) (i : Idx) :
    ContDiffAt ℝ ∞ (part i f) z :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=axis i))

lemma part_commute (hu : ContDiff ℝ ∞ u) (i j : Idx) (z : Z) :
    part i (part j u) z = part j (part i u) z := by
  have hd := (hu.contDiffAt (x:=z)).fderiv_right (m:=1) (by simp) |>.differentiableAt (by simp)
  have he (a b : Idx) : part a (part b u) z = fderiv ℝ (fderiv ℝ u) z (axis a) (axis b) := by
    unfold part realGrad
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const (axis b) z)).fderiv]
    simp
  rw [he,he]
  exact hu.contDiffAt.isSymmSndFDerivAt (by simp) _ _

def residual (i : Idx) (C : Z → Matrix Idx Idx ℝ) (u θ : Z → ℝ) (z : Z) : ℝ :=
  (∑ j, part j θ z * part i (flux C u j) z) - part i θ z * divergence C u z

lemma residual_identity (hC : SmoothCoeff V C) (ho : IsOpen V)
    (hu : ContDiff ℝ ∞ u) (hθ : Test V θ) (i : Idx) :
    IntegrableOn (residual i C u θ) V ∧ (∫ z in V, residual i C u θ z) = 0 := by
  have hd (j k : Idx) : ContinuousOn (part k (flux C u j)) V := by
    intro z hz
    exact (part_smooth (flux_smooth hC hu j z hz) k).continuousAt.continuousWithinAt
  have hi (j : Idx) : IntegrableOn (fun z => part j θ z * part i (flux C u j) z) V :=
    ((hθ.partial j).mul_integrable (hd j i)).integrableOn
  have hj (j : Idx) : IntegrableOn (fun z => part i θ z * part j (flux C u j) z) V :=
    ((hθ.partial i).mul_integrable (hd j j)).integrableOn
  have hr : residual i C u θ = fun z =>
      (∑ j, part j θ z * part i (flux C u j) z) - ∑ j, part i θ z * part j (flux C u j) z := by
    funext z
    rw [residual,← Finset.mul_sum]
    rfl
  rw [hr]
  have ha := integrable_finsetSum Finset.univ (fun j _ => hi j)
  have hb := integrable_finsetSum Finset.univ (fun j _ => hj j)
  refine ⟨ha.sub hb,?_⟩
  rw [integral_sub ha hb,integral_finsetSum _ (fun j _ => hi j),
    integral_finsetSum _ (fun j _ => hj j),sub_eq_zero]
  apply Finset.sum_congr rfl
  intro j _
  change (∫ z in V, realGrad θ z j * realGrad (flux C u j) z i) =
    ∫ z in V, realGrad θ z i * realGrad (flux C u j) z j
  rw [(hθ.partial j).ibp ho (flux_smooth hC hu j) i,
    (hθ.partial i).ibp ho (flux_smooth hC hu j) j]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z =>
    congrArg (· * flux C u j z) (part_commute hθ.smooth i j z))

def dCoeff (C : Z → Matrix Idx Idx ℝ) (i : Idx) (z : Z) : Matrix Idx Idx ℝ :=
  Matrix.of fun j k => part i (fun w => C w j k) z

lemma part_flux (hC : SmoothCoeff V C) (hu : ContDiff ℝ ∞ u) (i j : Idx) {z : Z} (hz : z ∈ V) :
    part i (flux C u j) z = (C z *ᵥ realGrad (part i u) z) j +
      (dCoeff C i z *ᵥ realGrad u z) j := by
  have h (k : Idx) := ((hC z hz j k).differentiableAt (by simp)).hasFDerivAt.fun_mul
    ((part_smooth (hu.contDiffAt (x:=z)) k).differentiableAt (by simp)).hasFDerivAt
  have he := congrArg (fun L : Z →L[ℝ] ℝ => L (axis i))
    (HasFDerivAt.fun_sum (u:=Finset.univ) (fun k _ => h k)).fderiv
  refine he.trans ?_
  simp only [sum_apply,add_apply,
    smul_apply,smul_eq_mul,
    Matrix.mulVec,dotProduct,← Finset.sum_add_distrib,dCoeff,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  change C z j k * part i (part k u) z + part k u z * part i (fun w => C w j k) z =
    C z j k * part k (part i u) z + part i (fun w => C w j k) z * part k u z
  rw [part_commute hu i k,mul_comm (part k u z)]

#print axioms residual_identity
#print axioms part_flux
end PolarVolumes.LocalLift.Sobolev