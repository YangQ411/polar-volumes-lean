import Results.FanResidual
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace PolarVolumes.Residual
open Matrix Set Area GoodCone Transverse Transverse.Label
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Vec) (F : Fan ι) (z : Plane)
  (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
  (p : Plane → Plane) (hp : Differentiable ℝ p)
  (hi : ∀ s, p s ∈ interior (body v z)) (hg : ∀ s, Input.Reference.g v F z (p s) = s)

include hv in
omit [Fintype ι] [DecidableEq ι] in
theorem label_derivative (q : Plane) (i : ι) :
    HasFDerivAt (fun y => labels v z y i) (cot ((rows F z).row i)) q := by
  have he : (fun y => labels v z y i) = (fun y => 1/3 + cot ((rows F z).row i) y) := by
    funext y
    have h := affine v F z hv i y
    change form (v i) (lift z y) = 1/3 + dot (F.p i - z) y
    unfold ℓ at h
    rw [normal, dot] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h
    unfold dot
    linarith
  rw [he]
  exact (cot _).hasFDerivAt.const_add _

include hv hp hi hg in
theorem inverse_action [Nonempty ι] (hz : z ∈ interior F.body) (s d : Plane) :
    fderiv ℝ p s d = (M (rows F z) (labels v z (p s)))⁻¹ *ᵥ d := by
  have dg := ((Input.Reference.smooth v F z hv _ (hi s)).differentiableAt
    (by simp)).hasFDerivAt.comp s (hp s).hasFDerivAt
  have he : Input.Reference.g v F z ∘ p = id := funext hg
  rw [he] at dg
  have eq := DFunLike.congr_fun (dg.unique (hasFDerivAt_id s)) d
  change fderiv ℝ (Input.Reference.g v F z) (p s) (fderiv ℝ p s d) = d at eq
  rw [← hessian_action v F z hv (p s) (hi s)] at eq
  have hr := full_rank v F z hv (Transverse.compact F v hv z hz)
  have hm := gram_pos _ _ hr (labels_pos v F z (p s) (hi s) hv)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hm.isUnit
  conv_rhs => rw [← eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

include hv hp hi hg in
theorem log_action [Nonempty ι] (hz : z ∈ interior F.body) (s d : Plane) (i : ι) :
    fderiv ℝ (fun x => Real.log (labels v z (p x) i)) s d =
      ∑ k, (((M (rows F z) (labels v z (p s)))⁻¹ * (rows F z)ᵀ) k i /
        labels v z (p s) i) * d k := by
  have hl := (labels_pos v F z (p s) (hi s) hv i).ne'
  have hd := ((label_derivative v F z hv (p s) i).comp s (hp s).hasFDerivAt).log hl
  have hr := full_rank v F z hv (Transverse.compact F v hv z hz)
  have hm := gram_pos _ _ hr (labels_pos v F z (p s) (hi s) hv)
  have ht := hm.isHermitian.eq
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at ht
  have ht' := Matrix.transpose_nonsing_inv (M (rows F z) (labels v z (p s)))
  rw [ht] at ht'
  change (fderiv ℝ (fun x => Real.log (((fun y => labels v z y i) ∘ p) x)) s) d = _
  rw [hd.fderiv]
  change (labels v z (p s) i)⁻¹ * dot ((rows F z).row i) (fderiv ℝ p s d) = _
  rw [inverse_action v F z hv p hp hi hg hz]
  have hd' (u w : Plane) : dot u w = u ⬝ᵥ w := by simp [dot,dotProduct,Fin.sum_univ_two]
  rw [hd', Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht']
  unfold dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.row]
  ring

include hv hp hi hg in
theorem log_lipschitz [Nonempty ι] (hz : z ∈ interior F.body) (hb : Bounded v F z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : ι) (s t : Plane),
      |Real.log (labels v z (p s) i) - Real.log (labels v z (p t) i)| ≤ C * ‖s - t‖ := by
  obtain ⟨B,hB,h⟩ := hb
  refine ⟨2*B,by positivity,?_⟩
  intro i s t
  let f := fun x => Real.log (labels v z (p x) i)
  have hf : Differentiable ℝ f := by
    intro x
    have hl := (labels_pos v F z (p x) (hi x) hv i).ne'
    exact (((label_derivative v F z hv (p x) i).comp x (hp x).hasFDerivAt).log hl).differentiableAt
  have hm (x : Plane) : ‖fderiv ℝ f x‖ ≤ 2*B := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro d
    unfold f
    rw [log_action v F z hv p hp hi hg hz,Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans (b := ∑ _k : Fin 2, B * ‖d‖) _ (by simp; linarith)
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_mul ((h _ (hi x)).2 k i) (norm_le_pi_norm d k)
      (abs_nonneg _) hB.le
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (Set.univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf x) (fun x _ => hm x) (mem_univ t) (mem_univ s)

include hv in
theorem reference_lipschitz [Nonempty ι] (hz : z ∈ interior F.body)
    (hgood : good v F.next) (T : Input.Target (body v z)) (height : ∀ i, (v i).2.2 = 1) :
    let U := Input.Reference.barrier v F z T height hv
    ∃ C : ℝ, 0 < C ∧ ∀ (i : ι) (s t : Plane),
      |Real.log (labels v z (U.q s) i) - Real.log (labels v z (U.q t) i)| ≤ C * ‖s - t‖ := by
  intro U
  exact log_lipschitz v F z hv U.q U.differentiable_q U.mem U.right hz
    (bounded v F z hv hz hgood)

#print axioms label_derivative
#print axioms inverse_action
#print axioms log_action
#print axioms log_lipschitz
#print axioms reference_lipschitz

end PolarVolumes.Residual
