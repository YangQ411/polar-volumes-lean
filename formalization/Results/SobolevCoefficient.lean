import Results.SobolevGraph
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

theorem smooth_L (i : Fin 2) (j : Idx) : ContDiff ℝ ∞ (fun z => L z i j) := by
  let P := (ContinuousLinearMap.proj j.1 : Z →L[ℝ] ℂ)
  have d : ContDiff ℝ ∞ (fun x : Z => (x j.1).re) := (Complex.reCLM.comp P).contDiff
  have e : ContDiff ℝ ∞ (fun x : Z => (x j.1).im) := (Complex.imCLM.comp P).contDiff
  simp only [L,Matrix.of_apply,realVec]
  split_ifs <;> first | exact d.div_const _ | exact e.div_const _ | exact contDiff_const

theorem smooth_det {A : Z → Matrix Idx Idx ℝ} {z : Z}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun w => A w i j) z) :
    ContDiffAt ℝ ∞ (fun w => (A w).det) z := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (contDiffAt_prod (fun i _ => h _ _))

theorem smooth_inverse {A : Z → Matrix Idx Idx ℝ} {z : Z}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun w => A w i j) z) (hd : (A z).det ≠ 0) (i j : Idx) :
    ContDiffAt ℝ ∞ (fun w => (A w)⁻¹ i j) z := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((smooth_det h).inv hd).mul
  apply smooth_det (A:=fun w => (A w).updateRow j (Pi.single i 1))
  intro l k
  by_cases he : l = j
  · subst l
    simpa using (contDiffAt_const (x:=z) (𝕜:=ℝ) (n:=∞) (c:=(Pi.single i (1:ℝ) : Idx → ℝ) k))
  simpa [he] using h l k

theorem smooth_block {V : Set Z} {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ z ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun t => S t i j) (y z))
    (hd : ∀ z ∈ V, (1 + Matrix.diagonal (y z) * S (y z)).det ≠ 0) :
    SmoothCoeff V (inverseBlock S) := by
  intro z hz i j
  apply smooth_inverse (A:=fun w => block (L w) (S (y w))) _ _ i j
  · intro l k
    simp only [block,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply]
    apply contDiffAt_const.add
    refine ContDiffAt.sum fun b _ => ContDiffAt.mul (ContDiffAt.sum fun a _ => ?_)
      (smooth_L b k).contDiffAt
    exact (smooth_L a l).contDiffAt.mul ((h z hz a b).comp z y_smooth.contDiffAt)
  · exact (block_det _ _ (L_mul_transpose z)).trans_ne (hd z hz)

#print axioms smooth_block
end PolarVolumes.LocalLift.Sobolev