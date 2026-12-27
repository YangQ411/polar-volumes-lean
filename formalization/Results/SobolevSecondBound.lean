import Results.SobolevSecondPoint
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Matrix Idx Idx ℝ} {u θ : Z → ℝ}
variable {χ : Z → ℝ}

def sqData (d : Data4) : ℝ := d.1 ⬝ᵥ d.1 + d.2^2

lemma sqData_pos {d : Data4} (hd : d ≠ 0) : 0 < sqData d := by
  by_cases h : d.1 = 0
  · have he : d.2 ≠ 0 := fun h' => hd (Prod.ext h h')
    simpa [sqData,h] using sq_pos_of_ne_zero he
  exact add_pos_of_pos_of_nonneg (dot_positive h) (sq_nonneg _)

lemma rem_smul (i : Idx) (C : Z → Mat4) (χ : Z → ℝ) (a : ℝ) (z : Z) (d : Data4) (c : ℝ) :
    remTerm i C χ a z (c • d) = c^2 * remTerm i C χ a z d := by
  have hr : cross i χ z (c • d) = c • cross i χ z d := by
    unfold cross
    simp only [Prod.smul_fst,Pi.smul_apply,smul_eq_mul,smul_smul]
    ring_nf
  have hq : correction i C χ z (c • d) = c • correction i C χ z d := by
    have e : Pi.single i (c * d.2) = c • (Pi.single i d.2 : Vec4) := by
      funext j
      by_cases he : j = i <;> simp [he]
    rw [correction,correction,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Matrix.mulVec_smul,
      e,← smul_sub,smul_comm]
  rw [remTerm,remTerm,hr,hq,errorTerm,errorTerm,Matrix.mulVec_smul,← smul_add]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

lemma rem_cont (hC : SmoothCoeff V C) (hχ : Test V χ) (a : ℝ) (i : Idx) :
    ContinuousOn (fun x : Z × Data4 => remTerm i C χ a x.1 x.2)
        (tsupport χ ×ˢ Metric.sphere (0 : Data4) 1) := by
  intro x hx
  have hz := hχ.inside hx.1
  apply ContinuousAt.continuousWithinAt
  have hM : ContinuousAt C x.1 := continuousAt_pi.mpr fun j =>
    continuousAt_pi.mpr fun k => (hC x.1 hz j k).continuousAt
  have hD : ContinuousAt (dCoeff C i) x.1 := continuousAt_pi.mpr fun j =>
    continuousAt_pi.mpr fun k => (part_smooth (hC x.1 hz j k) i).continuousAt
  have hG : ContinuousAt (realGrad χ) x.1 := continuousAt_pi.mpr fun j =>
    (part_smooth hχ.smooth.contDiffAt j).continuousAt
  have hχ' := hχ.smooth.continuous.continuousAt (x:=x.1)
  have hs : Continuous (fun t : ℝ => (Pi.single i t : Vec4)) := by
    apply continuous_pi
    intro k
    by_cases he : k = i <;> simp [he,continuous_const,continuous_id']
  unfold remTerm errorTerm cross correction
  fun_prop

lemma rem_bound (hC : SmoothCoeff V C) (hχ : Test V χ) (a : ℝ) (i : Idx) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ tsupport χ, ∀ d : Data4,
      remTerm i C χ a z d ≤ B * sqData d := by
  let U := tsupport χ ×ˢ Metric.sphere (0 : Data4) 1
  let f := fun x : Z × Data4 => remTerm i C χ a x.1 x.2 / sqData x.2
  have hc : ContinuousOn f U := by
    apply (rem_cont hC hχ a i).div
    · exact (show Continuous (fun x : Z × Data4 => sqData x.2) by
        unfold sqData
        fun_prop).continuousOn
    intro x hx
    refine (sqData_pos ?_).ne'
    intro he
    have := hx.2
    simp [he] at this
  have hu : IsCompact U := hχ.compact.prod (isCompact_sphere _ _)
  obtain ⟨B,hB⟩ := (hu.image_of_continuousOn hc).bddAbove
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro z hz d
  by_cases hd : d = 0
  · simp [hd,remTerm,errorTerm,cross,correction,sqData]
  have hn := norm_ne_zero_iff.mpr hd
  have hs : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : Data4) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]
  have hb : remTerm i C χ a z (‖d‖⁻¹ • d) / sqData (‖d‖⁻¹ • d) ≤ B :=
    hB ⟨(z,‖d‖⁻¹ • d),⟨hz,hs⟩,rfl⟩
  have he (c : ℝ) : sqData (c • d) = c^2 * sqData d := by
    simp only [sqData,Prod.smul_fst,Prod.smul_snd,dotProduct_smul,smul_dotProduct,smul_eq_mul]
    ring
  rw [rem_smul,he,mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hn))] at hb
  exact (div_le_iff₀ (sqData_pos hd)).mp (hb.trans (le_max_left _ _))

#print axioms rem_bound
end PolarVolumes.LocalLift.Sobolev