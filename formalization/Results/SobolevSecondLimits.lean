import Results.SobolevSecond
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Matrix Idx Idx ℝ} {u θ : Z → ℝ}

lemma part_sub {v : Z → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (k : Idx) :
    part k (u - v) = part k u - part k v := by
  funext z
  unfold part realGrad
  rw [fderiv_sub (hu.differentiable (by simp) z) (hv.differentiable (by simp) z)]
  rfl

lemma second_sub {v : Z → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i j : Idx) :
    part j (part i (u - v)) = part j (part i u) - part j (part i v) := by
  rw [part_sub hu hv]
  exact part_sub (contDiff_iff_contDiffAt.mpr (fun _ => part_smooth hu.contDiffAt _))
    (contDiff_iff_contDiffAt.mpr (fun _ => part_smooth hv.contDiffAt _)) _

lemma divergence_sub {v : Z → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hC : SmoothCoeff V C) {z : Z} (hz : z ∈ V) :
    divergence C (u-v) z = divergence C u z - divergence C v z := by
  have hf (k : Idx) : flux C (u-v) k = flux C u k - flux C v k := by
    funext w
    have h : realGrad (u-v) w = realGrad u w - realGrad v w :=
      funext fun j => congrFun (part_sub hu hv j) w
    simp only [flux,h,Matrix.mulVec_sub,Pi.sub_apply]
  rw [divergence,divergence,divergence,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  unfold realGrad
  rw [hf,fderiv_sub ((flux_smooth hC hu k z hz).differentiableAt (by simp))
    ((flux_smooth hC hv k z hz).differentiableAt (by simp))]
  rfl

lemma sq_coe {f : Scalar V} {u : Z → ℝ}
    (h : ⇑f =ᵐ[volume.restrict V] u) :
    (∫ z in V, (u z)^2) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [Real.inner_apply,hz,pow_two]

lemma cauchy_square {d : Idx → ℕ → Scalar V} {g : Idx → Scalar V}
    (hd : ∀ k, Tendsto (d k) atTop (𝓝 (g k))) {f : ℕ → Scalar V} {G : Scalar V}
    (hf : Tendsto f atTop (𝓝 G)) {a B : ℝ} (ha : 0 < a)
    {H : ℕ → Scalar V}
    (hh : ∀ n m, a^2 * ‖H n - H m‖^2 ≤
      B * ((∑ k, ‖d k n - d k m‖^2) + ‖f n - f m‖^2)) :
    CauchySeq H := by
  have ht {s : ℕ → Scalar V} {L : Scalar V} (hs : Tendsto s atTop (𝓝 L)) :
      Tendsto (fun p : ℕ × ℕ => ‖s p.1 - s p.2‖^2) atTop (𝓝 0) := by
    have tendsto_fst_atTop : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
      tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨(b,b),fun _ hp => hp.1⟩)
    have tendsto_snd_atTop : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
      tendsto_atTop.2 (fun b => eventually_atTop.2 ⟨(b,b),fun _ hp => hp.2⟩)
    simpa only [Function.comp_def,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow] using ((hs.comp tendsto_fst_atTop).sub (hs.comp tendsto_snd_atTop)).norm.pow 2
  have ht' := ((tendsto_finsetSum Finset.univ fun k _ => ht (hd k)).add (ht hf)).const_mul B
  simp only [Finset.sum_const_zero,add_zero,mul_zero] at ht'
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨p,hp⟩ := eventually_atTop.1 (ht'.eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < a^2 * ε^2)))
  refine ⟨max p.1 p.2,?_⟩
  intro n hn m hm
  have h := (hh n m).trans_lt (hp (n,m) ⟨le_trans (le_max_left _ _) hn,
    le_trans (le_max_right _ _) hm⟩)
  have he := lt_of_mul_lt_mul_left h (sq_nonneg a)
  rw [dist_eq_norm]
  nlinarith only [he,hε]

#print axioms divergence_sub
#print axioms cauchy_square
end PolarVolumes.LocalLift.Sobolev