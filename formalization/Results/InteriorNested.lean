import Results.InteriorGradient
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Mat4} {u θ χ η : Z → ℝ}

lemma open_nested (ho : IsOpen V) {x : Z} (hx : x ∈ V) :
    ∃ U : Set Z, IsOpen U ∧ U ⊆ V ∧ ∃ χ, Test V χ ∧ (∀ z ∈ U, χ z = 1) ∧
      ∃ η, Test U η ∧ ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ U ∧
        ∀ z ∈ Metric.closedBall x r, η z = 1 := by
  obtain ⟨χ,hχ,r,hr,hi,h1⟩ := cutoff_at ho hx
  exact ⟨Metric.ball x r,Metric.isOpen_ball,Metric.ball_subset_closedBall.trans hi,χ,hχ,
    fun z hz => h1 z (Metric.ball_subset_closedBall hz),
    cutoff_at Metric.isOpen_ball (Metric.mem_ball_self hr)⟩

lemma gradient_control {U : Set Z} (huo : IsOpen U) (hUV : U ⊆ V) (ho : IsOpen V) (hC : SmoothCoeff V C)
    (hχ : Test V χ) (h1 : ∀ z ∈ U, χ z = 1)
    {a : ℝ} (ha : 0 < a) (hel : ∀ z ∈ V, ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Z → ℝ), ContDiff ℝ ∞ u → MemLp u 2 (volume.restrict V) →
      MemLp (divergence C u) 2 (volume.restrict V) →
      ∀ j, (∫ z in U, (part j u z)^2) ≤
        M * ((∫ z in V, (u z)^2) + ∫ z in V, (divergence C u z)^2) := by
  obtain ⟨M,hM,hb⟩ := caccioppoli ho hC hχ ha hel
  refine ⟨M,hM,?_⟩
  intro u hu hm hf j
  have hg := hχ.mem (a:=part j u) (fun z _ =>
    (part_smooth hu.contDiffAt j).continuousAt.continuousWithinAt) ho
  have e : (∫ z in U, (part j u z)^2) = ∫ z in U, (χ z * part j u z)^2 := by
    exact setIntegral_congr_fun huo.measurableSet (fun z hz => by rw [h1 z hz,one_mul])
  rw [e]
  exact (integral_mono_measure (Measure.restrict_mono hUV le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _) hg.integrable_sq).trans (hb u hu hm hf j)

lemma jet_control {U : Set Z} (huo : IsOpen U) (hUV : U ⊆ V) (ho : IsOpen V)
    (hC : SmoothCoeff V C) (hχ : Test V χ) (h1 : ∀ z ∈ U, χ z = 1)
    {a : ℝ} (ha : 0 < a) (hel : ∀ z ∈ V, ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Z → ℝ), ContDiff ℝ ∞ u → MemLp u 2 (volume.restrict V) →
      MemLp (divergence C u) 2 (volume.restrict V) →
      (∀ i, MemLp (part i u) 2 (volume.restrict V)) →
      (∫ z in U, sqData (jet C u z)) ≤
        M * ((∫ z in V, (u z)^2) + ∫ z in V, (divergence C u z)^2) := by
  obtain ⟨M,hM,hb⟩ := gradient_control huo hUV ho hC hχ h1 ha hel
  refine ⟨(∑ _i : Idx, M) + 1,by positivity,?_⟩
  intro u hu hm hf hd
  have hμ : volume.restrict U ≤ volume.restrict V := Measure.restrict_mono hUV le_rfl
  have hi (i) := ((hd i).mono_measure hμ).integrable_sq
  have hj := (hf.mono_measure hμ).integrable_sq
  have he (z : Z) : sqData (jet C u z) = (∑ k, (part k u z)^2) + (divergence C u z)^2 := by
    simp only [sqData,jet,dotProduct,pow_two,part]
  simp only [he]
  rw [integral_add (integrable_finsetSum Finset.univ fun k _ => hi k) hj,
    integral_finsetSum _ (fun k _ => hi k),add_mul,one_mul,Finset.sum_mul]
  apply add_le_add (Finset.sum_le_sum fun k _ => hb u hu hm hf k)
  exact (integral_mono_measure hμ (Eventually.of_forall fun _ => sq_nonneg _) hf.integrable_sq).trans
    (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))

lemma cutoff_sq_eq {U : Set Z} (hUV : U ⊆ V) (hη : Test U η) (a : Z → ℝ) :
    (∫ z in V, (η z * a z)^2) = ∫ z in U, (η z * a z)^2 := by
  have he (z : Z) (hz : z ∉ U) : (η z * a z)^2 = 0 := by simp [hη.zero z hz]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => he z (fun h => hz (hUV h))),setIntegral_eq_integral_of_forall_compl_eq_zero he]

theorem hessian_control {U : Set Z} (huo : IsOpen U) (hUV : U ⊆ V) (ho : IsOpen V)
    (hC : SmoothCoeff V C) (hχ : Test V χ) (h1 : ∀ z ∈ U, χ z = 1) (hη : Test U η)
    {a : ℝ} (ha : 0 < a) (hel : ∀ z ∈ V, ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (i : Idx) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Z → ℝ), ContDiff ℝ ∞ u → MemLp u 2 (volume.restrict V) →
      MemLp (divergence C u) 2 (volume.restrict V) →
      (∀ i, MemLp (part i u) 2 (volume.restrict V)) →
      ∀ j, a^2 * (∫ z in V, (η z * part j (part i u) z)^2) ≤
        M * ((∫ z in V, (u z)^2) + ∫ z in V, (divergence C u z)^2) := by
  obtain ⟨M,hM,hb⟩ := jet_control huo hUV ho hC hχ h1 ha hel
  obtain ⟨B,hB,he⟩ := second_estimate huo (C:=C)
    (fun z hz => hC z (hUV hz)) hη ha (fun z hz => hel z (hUV hz)) i
  refine ⟨B*M,mul_nonneg hB hM,?_⟩
  intro u hu hm hf hd j
  have hμ : volume.restrict U ≤ volume.restrict V := Measure.restrict_mono hUV le_rfl
  rw [cutoff_sq_eq hUV hη,mul_assoc B M]
  exact (he u hu (fun i => (hd i).mono_measure hμ) (hf.mono_measure hμ) j).trans
    (mul_le_mul_of_nonneg_left (hb u hu hm hf hd) hB)

#print axioms gradient_control
#print axioms hessian_control
end PolarVolumes.LocalLift.Sobolev
