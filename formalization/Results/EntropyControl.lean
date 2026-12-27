import Results.WeightedCompact
import Results.ReferenceEntropy
noncomputable section
namespace PolarVolumes.Transverse.Compactness
open Area MeasureTheory Set Filter Oscillation Metric Label GoodCone
open scoped Topology ContDiff

open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z x q : Plane} {t : ℝ}

lemma lower_label (height : ∀ i, (v i).2.2 = 1) (hx : x ∈ body v z)
    (hq : (2:ℝ) • q ∈ body v z) (ht : t ∈ Icc (0:ℝ) (1/2)) (i : ι) :
    t^2 / 2 ≤ ℓ v z (path x q t) i := by
  have e : ℓ v z (path x q t) i =
      (1-t^2)*ℓ v z x i + t^2*((1+ℓ v z ((2:ℝ) • q) i)/2) := by
    simp [ℓ,path,form,lift,dot,height]
    ring
  rw [e]
  have h1 : 0 ≤ ℓ v z x i := mul_nonneg (by norm_num) (hx i)
  have h2 : 0 ≤ ℓ v z ((2:ℝ) • q) i := mul_nonneg (by norm_num) (hq i)
  have h3 : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
  nlinarith [mul_nonneg h3 h1,mul_nonneg (sq_nonneg t) h2]

lemma entropy_control (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, form (v i) a = a.1 + dot (F.p i) a.2)
    (hx : x ∈ body v z) (hq : (2:ℝ) • q ∈ body v z)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (hp : 0 < t) (d : Plane) :
    t^2 * dot (fderiv ℝ (Input.Reference.g v F z) (path x q t) d) d ≤
    (1/3:ℝ) * (∑ i, 2 * (2*‖normal F z i‖)^2) * ‖d‖^2 := by
  have hh (i) := lower_label height hx hq ht i
  have h0 (i) : 0 < ℓ v z (path x q t) i := lt_of_lt_of_le (by positivity) (hh i)
  have hy : path x q t ∈ interior (body v z) := by
    rw [open_target F v hv]
    intro i
    exact pos_of_mul_pos_right (h0 i) (by norm_num : (0:ℝ) ≤ 3)
  let y := path x q t
  have e : dot (fderiv ℝ (Input.Reference.g v F z) y d) d = (1/3:ℝ) *
      ∑ i, (ℓ v z y i)⁻¹ * (dot (normal F z i) d)^2 := by
    rw [Input.Reference.matrix v F z hv y hy]
    rw [show ∀ b : Plane, dot b d = cotL b d from fun _ => rfl]
    rw [smul_apply,sum_apply,map_smul,map_sum,smul_apply,sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show ∀ b : Plane, cotL b d = dot b d from fun _ => rfl]
    simp [outer,cot_apply,dot]
    ring
  rw [e,mul_left_comm, mul_assoc (1/3:ℝ), Finset.mul_sum,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  have h1 : t^2 * (ℓ v z y i)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (h0 i)]
    linarith [hh i]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (pair_bound (normal F z i) d) 2
  rw [sq_abs,mul_pow] at h2
  rw [← mul_assoc, mul_assoc (2:ℝ) ((2*‖normal F z i‖)^2)]
  exact mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)


variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- A bounded perturbation of the labelled entropy at any fixed time suffices.
The last hypothesis is the cotangent Cauchy inequality for the dual metric. -/
theorem entropy_compact [Nonempty ι] (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (J : E →L[ℝ] H) (D : Submodule ℝ E) (hD : Dense (D : Set E))
    (f : D →ₗ[ℝ] Plane → ℝ) (hf : ∀ u, ContDiff ℝ 1 (f u))
    (he : ∀ u, (∫ x in body v z, f u x ^ 2) = ‖J u‖^2)
    (hj : ∀ u, ‖J u‖ ≤ ‖u‖)
    {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ u, ∃ G : Plane → ℝ, Continuous G ∧ (∀ z, 0 ≤ G z) ∧
      (∫ z in body v z, G z) ≤ ‖u‖^2 ∧
      ∀ y ∈ interior (body v z), ∀ d : Plane, (fderiv ℝ (f u) y d)^2 ≤
       G y * (dot (fderiv ℝ (Input.Reference.g v F z) y d) d + L * ‖d‖^2)) :
    IsCompactOperator J := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (zero_interior F v hv z))
  have hs : closedBall (0:Plane) (2*(r/8)) ⊆ body v z :=
    (closedBall_subset_ball (by linarith : 2*(r/8)<r)).trans hsub
  let A := (1/3:ℝ) * (∑ i, 2 * (2*‖normal F z i‖)^2)
  have hA : 0 ≤ A := by unfold A; positivity
  refine compact_embedding (Transverse.convex F v hv z) (Transverse.compact F v hv z hz)
    (by positivity : 0 < r/8) hs (add_nonneg hA hL) J D hD f hf he hj ?_
  intro u
  obtain ⟨G,hg,hn,hi,hb⟩ := hw u
  refine ⟨G,hg,hn,hi,?_⟩
  intro q hq x hx t ht
  by_cases h0 : t = 0
  · rw [h0,zero_pow (by norm_num : 2 ≠ 0),zero_mul]
    exact mul_nonneg (add_nonneg hA hL) (hn _)
  have hp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
  have hq' : (2:ℝ) • q ∈ body v z := by
    apply hsub
    rw [mem_closedBall,dist_zero_right] at hq
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  let y := path x q t
  have hy : y ∈ interior (body v z) := by
    rw [open_target F v hv]
    intro i
    have e : 0 < ℓ v z y i := lt_of_lt_of_le (by positivity) (lower_label height hx hq' ht i)
    exact pos_of_mul_pos_right e (by norm_num : (0:ℝ) ≤ 3)
  have hnorm : ‖fderiv ℝ (f u) y‖ ≤ Real.sqrt ((A+L) * G y) / t := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    have ht1 : t^2 ≤ 1 := by nlinarith [ht.2]
    have aux : t^2 * (dot (fderiv ℝ (Input.Reference.g v F z) y d) d + L * ‖d‖^2) ≤
        (A+L) * ‖d‖^2 := by
      rw [mul_add,add_mul]
      exact add_le_add (entropy_control height hv hx hq' ht hp d)
        (mul_le_of_le_one_left (by positivity) ht1)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (mul_nonneg (add_nonneg hA hL) (hn y))]
    calc
      _ ≤ G y * (t^2 * (dot (fderiv ℝ (Input.Reference.g v F z) y d) d + L * ‖d‖^2)) := by
        linarith only [mul_le_mul_of_nonneg_right (hb y hy d) (sq_nonneg t)]
      _ ≤ G y * ((A+L) * ‖d‖^2) := mul_le_mul_of_nonneg_left aux (hn y)
      _ = _ := by ring
  rw [le_div_iff₀ hp] at hnorm
  have he' := pow_le_pow_left₀ (by positivity) hnorm 2
  rw [Real.sq_sqrt (mul_nonneg (add_nonneg hA hL) (hn y)),mul_pow,mul_comm] at he'
  exact he'

#print axioms entropy_compact
end PolarVolumes.Transverse.Compactness
