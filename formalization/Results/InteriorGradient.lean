import Results.InteriorPoint
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Mat4} {u θ χ η : Z → ℝ}

theorem caccioppoli (ho : IsOpen V) (hC : SmoothCoeff V C) (hχ : Test V χ)
    {a : ℝ} (ha : 0 < a) (hel : ∀ z ∈ V, ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : Z → ℝ), ContDiff ℝ ∞ u → MemLp u 2 (volume.restrict V) →
      MemLp (divergence C u) 2 (volume.restrict V) →
      ∀ j, (∫ z in V, (χ z * part j u z)^2) ≤
        M * ((∫ z in V, (u z)^2) + ∫ z in V, (divergence C u z)^2) := by
  obtain ⟨M,hM,hb⟩ := crossSq_bound hC hχ ha
  refine ⟨M / a^2,by positivity,?_⟩
  intro u hu hm hf j
  obtain ⟨hi,he⟩ := test_identity ho hC hu (test_squared hχ hu)
  have hg := hχ.mem (a:=part j u) (fun z _ =>
    (part_smooth hu.contDiffAt j).continuousAt.continuousWithinAt) ho
  have hl := hg.integrable_sq.const_mul (a^2)
  have hr := hi.const_mul (2*a)
  have hs := (hm.integrable_sq.add hf.integrable_sq).const_mul M
  have hle := integral_mono_ae hl (hr.add hs) (by
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    exact cacc_point hu hχ ha (hel z hz) (hb z) j)
  simp only [Pi.add_apply] at hs hle
  rw [integral_add hr hs,integral_const_mul,integral_const_mul,integral_const_mul,he,
    mul_zero,zero_add,integral_add hm.integrable_sq hf.integrable_sq] at hle
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm _ (a^2)]
  exact hle

theorem cutoff_pair (ho : IsOpen V) {x : Z} (hx : x ∈ V) :
    ∃ χ η, Test V χ ∧ Test V η ∧ (∀ z ∈ tsupport η, χ z = 1) ∧
      ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ V ∧ ∀ z ∈ Metric.closedBall x r, η z = 1 := by
  obtain ⟨χ,hχ,r,hr,hi,h1⟩ := cutoff_at ho hx
  obtain ⟨η,hη,s,hs,hj,h2⟩ := cutoff_at Metric.isOpen_ball (Metric.mem_ball_self (x:=x) hr)
  have h0 := Metric.ball_subset_closedBall.trans hi
  exact ⟨χ,η,hχ,⟨hη.smooth,hη.compact,hη.inside.trans h0⟩,
    fun _ hz => h1 _ (Metric.ball_subset_closedBall (hη.inside hz)),s,hs,hj.trans h0,h2⟩

#print axioms caccioppoli
#print axioms cutoff_pair
end PolarVolumes.LocalLift.Sobolev
