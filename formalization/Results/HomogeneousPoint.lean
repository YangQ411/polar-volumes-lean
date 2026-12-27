import Results.HomogeneousSpace
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7000
variable {V : Set Z}

def first : Z →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj (R:=ℝ) (0:Fin 2))

lemma first_axis : first (axis (0,0)) = 1 := by
  simp [first,axis]

theorem test_poincare (ho : IsOpen V) (hb : ∀ x ∈ V, |first x| ≤ 1)
    {u : Z → ℝ} (hu : Test V u) :
    (∫ z in V, u z ^ 2) ≤ 4 * ∫ z in V, realGrad u z (0,0) ^ 2 := by
  let j : Idx := (0,0)
  let v := fun z => u z * first z
  have hd : ContDiff ℝ ∞ v := hu.smooth.mul first.contDiff
  have he (z : Z) : realGrad v z j = u z + realGrad u z j * first z := by
    unfold v realGrad
    rw [fderiv_fun_mul (hu.smooth.differentiable (by simp) z) (first.differentiable z),
      first.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul,j,first_axis]
    ring
  have h := hu.ibp ho (f:=v) (fun _ _ => hd.contDiffAt) j
  have hi : IntegrableOn (fun z => u z * realGrad v z j) V :=
    (hu.mul_integrable (fun z _ => (((hd.fderiv_right (m:=1) (by simp)).clm_apply
      (contDiff_const (c:=axis j))).continuous.continuousAt.continuousWithinAt))).integrableOn
  have hj : IntegrableOn (fun z => realGrad u z j * v z) V :=
    ((hu.partial j).mul_integrable hd.continuous.continuousOn).integrableOn
  have hk := hu.memLp.integrable_sq
  have hl := (hu.partial j).memLp.integrable_sq
  have hh := integral_mono_ae hk (((hi.add hj).const_mul 2).add (hl.const_mul 4)) (by
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    simp only [Pi.add_apply,he,v]
    have ht := sq_le_sq.mpr (by simpa using hb z hz : |first z| ≤ |(1:ℝ)|)
    nlinarith only [sq_nonneg (u z + 2 * realGrad u z j * first z),
      mul_le_mul_of_nonneg_left ht (sq_nonneg (realGrad u z j))])
  rw [integral_add' ((hi.add hj).const_mul _) (hl.const_mul _),integral_const_mul,
    integral_const_mul,integral_add' hi hj,h,neg_add_cancel,mul_zero,zero_add] at hh
  exact hh

lemma norm_sq (u : Scalar V) {v : Z → ℝ} (h : ⇑u =ᵐ[volume.restrict V] v) :
    ‖u‖^2 = ∫ x in V, (v x)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp [Real.inner_apply,hx,pow_two]

theorem poincare (ho : IsOpen V) (hb : ∀ x ∈ V, |first x| ≤ 1)
    (u : zeroSpace V) :
    ‖u.val none‖^2 ≤ 4 * ∑ i : Idx, ‖u.val (some i)‖^2 := by
  have h : IsClosed {x : Ambient V | ‖x none‖^2 ≤ 4 * ‖x (some (0,0))‖^2} :=
    isClosed_le ((component (V:=V) none).continuous.norm.pow 2)
      (continuous_const.mul ((component (V:=V) (some (0,0))).continuous.norm.pow 2))
  have hs : (Core V : Set (Ambient V)) ⊆ {x | ‖x none‖^2 ≤ 4 * ‖x (some (0,0))‖^2} := by
    rintro x ⟨v,hv,he,hd⟩
    change ‖x none‖^2 ≤ 4 * ‖x (some (0,0))‖^2
    rw [norm_sq _ he,norm_sq _ (hd (0,0))]
    exact test_poincare ho hb hv
  have ht : ‖u.val none‖^2 ≤ 4 * ‖u.val (some (0,0))‖^2 :=
    closure_minimal hs h u.property
  exact ht.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=fun i : Idx => ‖u.val (some i)‖^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (0,0))) (by norm_num))

theorem norm_split (u : zeroSpace V) :
    ‖u‖^2 = ‖u.val none‖^2 + ∑ i : Idx, ‖u.val (some i)‖^2 := by
  change ‖u.val‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2 _ u.val,Fintype.sum_option]

#print axioms test_poincare
#print axioms poincare

end PolarVolumes.LocalLift.Sobolev.Dirichlet
