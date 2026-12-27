import Results.FacetInverse

noncomputable section
namespace PolarVolumes.Gap.Trace
open Area Set Transverse Transverse.Input Transverse.Label GoodCone
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] (v : ι → Vec) (F : Fan ι) (z : Plane)
    (hv : ∀ a i, form (v i) a = a.1 + dot (F.p i) a.2)

include hv in
theorem entropy_pairing (y : Plane) (hy : y ∈ interior (body v z)) (d : Plane) :
    dot (fderiv ℝ (Reference.g v F z) y d) d = (1/3:ℝ) *
      ∑ i, (ℓ v z y i)⁻¹ * (dot (normal F z i) d)^2 := by
  rw [Reference.matrix v F z hv y hy]
  rw [show ∀ b : Plane, dot b d = cotL b d from fun _ => rfl]
  rw [smul_apply,sum_apply,map_smul,map_sum,smul_apply,sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show ∀ b : Plane, cotL b d = dot b d from fun _ => rfl]
  simp [outer,cot_apply,dot]
  ring

include hv in
theorem entropy_order {p q : Plane} (hp : p ∈ interior (body v z))
    (hq : q ∈ interior (body v z)) {a : ℝ}
    (ha : ∀ i, a * Residual.labels v z p i ≤ Residual.labels v z q i) (d : Plane) :
    a * dot (fderiv ℝ (Reference.g v F z) q d) d ≤
      dot (fderiv ℝ (Reference.g v F z) p d) d := by
  rw [entropy_pairing v F z hv p hp, entropy_pairing v F z hv q hq,
    mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by norm_num)
  intro i _
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have he : a * ℓ v z p i ≤ ℓ v z q i := by
    change a * (3 * Residual.labels v z p i) ≤ 3 * Residual.labels v z q i
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ha i) (by norm_num)
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (signs v F z hv hq i)
    (signs v F z hv hp i),one_mul]
  exact he

variable [Nonempty ι] {f g : Plane → ℝ} {B R : ℝ}

include hv in
/-- Uniform dual quadratic comparison at the same interior moment point. -/
theorem same_moment (hz : z ∈ interior F.body)
    (U V : Barrier (body v z)) (hw : V.g = Reference.g v F z)
    (A : Primal (body v z) f U.q) (G : Primal (body v z) g V.q)
    (h : Estimate f g B R) (y : Plane) (hy : y ∈ interior (body v z)) (d : Plane) :
    ((1/B)/(R*B)) * dot (fderiv ℝ (Reference.g v F z) y d) d ≤
      dot (fderiv ℝ U.g y d) d ∧
    dot (fderiv ℝ U.g y d) d ≤
      ((R*B)/(1/B)) * dot (fderiv ℝ (Reference.g v F z) y d) d := by
  let x := U.g y
  have e : U.q x = y := U.left y hy
  have hb := factor_pos U V A G h
  have ha := one_div_pos.mpr h.1
  have hf := facet_comparison v F z hv hz A G h x
  rw [e] at hf
  have hi := inverse_comparison U V A G h x d
  rw [e,hw] at hi
  have lo := entropy_order v F z hv (V.mem x) hy (fun i => (hf i).1) d
  have up := entropy_order v F z hv hy (V.mem x) (a := 1/(R*B))
    (fun i => by rw [one_div,inv_mul_le_iff₀ hb]; exact (hf i).2) d
  rw [one_div (R*B),inv_mul_le_iff₀ hb] at up
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hb,mul_comm _ (R*B)]
    exact lo.trans hi.2
  · rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm _ (1/B)]
    exact hi.1.trans up

#print axioms entropy_order
#print axioms same_moment
end PolarVolumes.Gap.Trace
