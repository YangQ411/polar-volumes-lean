import Results.ZeroShiftFar
noncomputable section
namespace PolarVolumes.Transverse.Compactness
open Area MeasureTheory Set Filter Oscillation Metric
open scoped Topology ContDiff

variable {K : Set Plane} {ρ C : ℝ}

lemma endscale (hk : IsCompact K) (hr : 0 < ρ) (hz : (0:Plane) ∈ K) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x ∈ K, (1-a^2)*dist x 0 < a^2 * ρ := by
  let F (a : ℝ) := a^2 * ρ - (1-a^2)*Metric.diam K
  have hf : Continuous F := by unfold F; fun_prop
  have hh : 0 < F 1 := by simpa [F] using hr
  have ha := (hf.continuousWithinAt (x:=1) (s:=Iio 1)).eventually (lt_mem_nhds hh)
  have hb : ∀ᶠ a : ℝ in 𝓝[<] 1, a < 1 := self_mem_nhdsWithin
  have hc : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a :=
    (lt_mem_nhds (show (0:ℝ)<1 by norm_num) : ∀ᶠ a : ℝ in 𝓝 1, 0 < a).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,ha,hb,hc⟩ := (ha.and (hb.and hc)).exists
  refine ⟨a,hc,hb,fun x hx => ?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hk.isBounded hx hz)
    (by nlinarith : 0 ≤ 1-a^2)) (sub_pos.mp ha)

theorem anchored (h : Convex ℝ K) (hk : IsCompact K)
    (hr : 0 < ρ) (hs : closedBall 0 (2*ρ) ⊆ K) (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f G : Plane → ℝ), ContDiff ℝ 1 f → Continuous G → (∀ z, 0 ≤ G z) →
      (∀ q ∈ closedBall 0 (2*ρ), ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) 1,
        t^2 * ‖fderiv ℝ f (path x q t)‖^2 ≤ C * G (path x q t)) →
      ∃ c : ℝ, (∫ x in K, (f x - c)^2) ≤ D * ∫ y in K, G y := by
  obtain ⟨a,ha,ha',hy⟩ := endscale hk hr (hs (mem_closedBall_self (by positivity)))
  let B := closedBall (0:Plane) ρ
  let m := volume.real B
  have hm : 0 < m := ENNReal.toReal_pos (measure_closedBall_pos volume (0:Plane) hr).ne'
    (isCompact_closedBall _ _).measure_ne_top
  let D := 2 * volume.real (closedBall (0:Plane) (2*ρ)) *
          (4 * ((1-a^2)^2)⁻¹ * a^2 * Metric.diam K^2 * C)
  refine ⟨D/m, by unfold D; positivity,?_⟩
  intro f G hf hg hn hb
  let c := sample B a f 0 / m
  let F := fun x => f x - c
  have hF : ContDiff ℝ 1 F := hf.sub contDiff_const
  have hz : |sample B a F 0| ≤ volume.real B * 0 := by
    have hf' := hf.continuous
    have hu : Continuous (fun q => f (path 0 q a)) := by unfold path;fun_prop
    have hi := hu.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall 0 ρ)
    have hi' : IntegrableOn (fun _ => c) B volume := integrableOn_const (isCompact_closedBall _ _).measure_ne_top
    unfold sample F
    rw [integral_sub hi hi',setIntegral_const,smul_eq_mul]
    change |sample B a f 0 - m * (sample B a f 0 / m)| ≤ _
    rw [mul_div_cancel₀ _ hm.ne',sub_self,abs_zero,mul_zero]
  have he := far_test h hk hr hs ha ha' hy F G C 0 hF hg hn hc (by
    intro q hq x hx t ht
    unfold F
    rw [fderiv_sub_const]
    exact hb q hq x hx t ⟨ht.1,ht.2.trans ha'.le⟩) hz
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add] at he
  refine ⟨c,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm]
  unfold D
  exact he.trans (le_of_eq (by ring))

#print axioms anchored
end PolarVolumes.Transverse.Compactness