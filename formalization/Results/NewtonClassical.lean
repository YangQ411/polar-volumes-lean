import Results.DistributionTests
import Results.NewtonPotential
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set MeasureTheory Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

lemma holder_continuous {V : Type} [NormedAddCommGroup V] {α M : ℝ} {u : E → V}
    (hα : 0 < α) (h : ∀ x y, ‖u x-u y‖ ≤ M * dist x y ^ α) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  have ht : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) :=
    by simpa using (continuous_id.dist (continuous_const (y:=x))).tendsto x
  have ht' : Tendsto (fun y => M * dist y x ^ α) (𝓝 x) (𝓝 0) :=
    by simpa using (ht.rpow_const_nhds_zero hα).const_mul M
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun y => dist_nonneg)
    (fun y => by rw [dist_eq_norm]; exact h y x) ht'

lemma jet_hessian_continuous {g : E → ℝ} {α M : ℝ}
    (hα : 0 < α) (hg : Jet univ α M g) :
    Continuous (fderiv ℝ (fderiv ℝ g)) :=
  holder_continuous (u:=fderiv ℝ (fderiv ℝ g)) (M:=M) hα (fun x y => hg.2 x trivial y trivial)

lemma jet_dir2_cont {g : E → ℝ} {α M : ℝ}
    (hα : 0 < α) (hg : Jet univ α M g) (v : E) :
    Continuous (dirD v (dirD v g)) := by
  have h (x : E) : dirD v (dirD v g) x = fderiv ℝ (fderiv ℝ g) x v v := by
    unfold dirD
    rw [fderiv_clm_apply (hg.1 x trivial).2.1 (differentiableAt_const v)]
    simp
  rw [funext h]
  exact ((jet_hessian_continuous hα hg).clm_apply continuous_const).clm_apply continuous_const

theorem jet_lap_cont {g : E → ℝ} {α M : ℝ}
    (hα : 0 < α) (hg : Jet univ α M g) : Continuous (lap g) :=
  continuous_finsetSum _ fun _ _ => jet_dir2_cont hα hg _

lemma weak_ibp {f g : E → ℝ} (hf : Differentiable ℝ f)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (v : E)
    (hd : Continuous (dirD v f)) :
    (∫ x, f x * dirD v g x) = - ∫ x, dirD v f x * g x := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v:=v) (f:=f) (g:=g)
    ?_ ?_ ?_ (fun x _ => hf x) (fun x _ => hg.differentiable (by simp) x)
  · exact hd.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hg.continuous hc
  · exact hf.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (dir_smooth hg v).continuous (dir_compact hc v)
  · exact hf.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hg.continuous hc

theorem jet_ibp {g φ : E → ℝ} {α M : ℝ}
    (hα : 0 < α) (hg : Jet univ α M g) (hp : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) : (∫ x, g x * lap φ x) = ∫ x, lap g x * φ x := by
  have hd : Differentiable ℝ g := fun x => (hg.1 x trivial).1
  have hD (v : E) : Differentiable ℝ (dirD v g) :=
    fun x => (hg.1 x trivial).2.1.clm_apply (differentiableAt_const v)
  simp only [lap,Finset.mul_sum,Finset.sum_mul]
  rw [integral_finsetSum,integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro i _
    rw [weak_ibp hd (dir_smooth hp _) (dir_compact hk _) _ (hD _).continuous,
      weak_ibp (hD _) hp hk _ (jet_dir2_cont hα hg _),neg_neg]
  · intro i _
    exact (jet_dir2_cont hα hg _).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      hp.continuous hk
  · intro i _
    exact hd.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (dir_smooth (dir_smooth hp _) _).continuous (dir_compact (dir_compact hk _) _)

theorem classical_of_weak {U : Set E} {g f : E → ℝ} {α M : ℝ}
    (hU : IsOpen U) (hα : 0 < α) (hg : Jet univ α M g) (hf : Continuous f)
    (heq : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, g x * lap φ x) = ∫ x, f x * φ x) : EqOn (lap g) f U := by
  have h := jet_lap_cont hα hg
  have ht : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, φ x • (lap g x - f x)) = 0 := by
    intro φ hp hk hu
    have hi : Integrable (fun x => lap g x * φ x) :=
      h.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hp.continuous hk
    have hj : Integrable (fun x => f x * φ x) :=
      hf.locallyIntegrable.integrable_smul_right_of_hasCompactSupport hp.continuous hk
    simp only [smul_eq_mul,mul_comm (φ _),sub_mul]
    rw [integral_sub hi hj,
      ← jet_ibp hα hg hp hk,heq φ hp hk hu,sub_self]
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((h.sub hf).locallyIntegrable.locallyIntegrableOn U) ht
  refine Measure.eqOn_open_of_ae_eq (μ:=volume) ?_ hU h.continuousOn hf.continuousOn
  apply (ae_restrict_iff' hU.measurableSet).2
  filter_upwards [hz] with x hx hu using sub_eq_zero.mp (hx hu)

#print axioms jet_ibp
#print axioms classical_of_weak
end PolarVolumes.Schauder.Newton