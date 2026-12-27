import Results.BoundaryTransfer

noncomputable section
namespace PolarVolumes.LocalLift
open Area Set Matrix
open scoped ContDiff MatrixOrder Topology

abbrev Four := Fin 2 × Fin 2
abbrev Polar := Fin 2 → ℂ

theorem woodbury (w : Polar) (S : Mat₂) (hd : (block (L w) S).det ≠ 0) :
    (block (L w) S)⁻¹ = 1 - (L w)ᵀ * S * (1 + diagonal (y w) * S)⁻¹ * L w := by
  rw [block_det _ _ (L_mul_transpose _)] at hd
  apply Matrix.inv_eq_left_inv
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc _ (L w),
    block_intertwines _ _ (L_mul_transpose w),← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hd),block,add_sub_cancel_right]

theorem smoothL (w : Polar) (i : Fin 2) (j : Four) :
    ContDiffAt ℝ ∞ (fun z => L z i j) w := by
  let P := (ContinuousLinearMap.proj j.1 : Polar →L[ℝ] ℂ)
  have d : ContDiff ℝ ∞ (fun x : Polar => (x j.1).re) := (Complex.reCLM.comp P).contDiff
  have e : ContDiff ℝ ∞ (fun x : Polar => (x j.1).im) := (Complex.imCLM.comp P).contDiff
  simp only [L, Matrix.of_apply, realVec]
  split_ifs
  · exact d.contDiffAt.div_const _
  · exact e.contDiffAt.div_const _
  · exact contDiffAt_const

theorem smoothInverse (S : Plane → Mat₂) (w : Polar)
    (hs : ∀ i j, ContDiffAt ℝ ∞ (fun t => S t i j) (y w))
    (hp : (block (L w) (S (y w))).PosDef) (a b : Four) :
    ContDiffAt ℝ ∞ (fun z => (block (L z) (S (y z)))⁻¹ a b) w := by
  let A := fun z => (1 : Mat₂) + diagonal (y z) * S (y z)
  have cs (i j) : ContDiffAt ℝ ∞ (fun z => S (y z) i j) w :=
    (hs i j).comp w y_smooth.contDiffAt
  have ca (i j : Fin 2) : ContDiffAt ℝ ∞ (fun z => A z i j) w := by
    simp only [A,Matrix.add_apply,Matrix.diagonal_mul]
    exact contDiffAt_const.add (((contDiff_apply ℝ _ i).contDiffAt.comp w
      y_smooth.contDiffAt).mul (cs i j))
  have cd : ContDiffAt ℝ ∞ (fun z => (A z).det) w := by
    simp only [Matrix.det_fin_two]
    exact ((ca 0 0).mul (ca 1 1)).sub ((ca 0 1).mul (ca 1 0))
  have ne : (A w).det ≠ 0 := by
    rw [← block_det _ _ (L_mul_transpose w)]
    exact hp.det_pos.ne'
  have ci (i j : Fin 2) : ContDiffAt ℝ ∞ (fun z => (A z)⁻¹ i j) w := by
    simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
    apply (cd.inv ne).mul
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;>
      first | exact ca _ _ | exact (ca _ _).neg
  have cf : ContDiffAt ℝ ∞
      (fun z => ((1 : Matrix Four Four ℝ) - (L z)ᵀ * S (y z) * (A z)⁻¹ * L z) a b) w := by
    simp only [Matrix.sub_apply, Matrix.mul_apply,Matrix.transpose_apply]
    apply contDiffAt_const.sub
    refine ContDiffAt.sum (fun i _ => ContDiffAt.mul ?_ (smoothL w i b))
    refine ContDiffAt.sum (fun j _ => ContDiffAt.mul ?_ (ci j i))
    exact ContDiffAt.sum (fun k _ => (smoothL w k a).mul (cs k j))
  apply cf.congr_of_eventuallyEq
  filter_upwards [cd.continuousAt.eventually_ne ne] with z hz
  rw [woodbury z _ (by rw [block_det _ _ (L_mul_transpose z)];exact hz)]

#print axioms woodbury
#print axioms smoothInverse
end PolarVolumes.LocalLift
