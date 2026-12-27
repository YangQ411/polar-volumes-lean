import Results.SobolevSecondLimits
import Results.SobolevSecondEstimate
import Results.SobolevGraph
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Matrix Idx Idx ℝ} {u θ : Z → ℝ}
variable {χ : Z → ℝ}

lemma jet_integral {d : Idx → Scalar V} {f : Scalar V}
    (hd : ∀ k, ⇑(d k) =ᵐ[volume.restrict V] part k u)
    (hf : ⇑f =ᵐ[volume.restrict V] divergence C u) :
    (∫ z in V, sqData (jet C u z)) = (∑ k, ‖d k‖^2) + ‖f‖^2 := by
  have hi (k) := ((memLp_congr_ae (hd k)).mp (Lp.memLp (d k))).integrable_sq
  have hj := ((memLp_congr_ae hf).mp (Lp.memLp f)).integrable_sq
  have he (z : Z) : sqData (jet C u z) = (∑ k, (part k u z)^2) + (divergence C u z)^2 := by
    simp only [sqData,jet,dotProduct,pow_two,part]
  simp only [he]
  rw [integral_add (integrable_finsetSum Finset.univ fun k _ => hi k) hj,
    integral_finsetSum _ (fun k _ => hi k), sq_coe hf]
  exact congrArg (· + ‖f‖^2) (Finset.sum_congr rfl fun k _ => sq_coe (hd k))

def LocalSecond (χ : Z → ℝ) (i j : Idx) (g G : Scalar V)
    (d : Idx → Scalar V) (u : ℕ → Z → ℝ) (a B : ℝ) : Prop :=
  ∃ (H : Scalar V) (s : ℕ → Scalar V),
    (∀ n, ⇑(s n) =ᵐ[volume.restrict V] (fun z => χ z * part j (part i (u n)) z)) ∧
    Tendsto s atTop (𝓝 H) ∧
    a^2 * ‖H‖^2 ≤ B * ((∑ k, ‖d k‖^2) + ‖G‖^2) ∧
    ∀ θ, Test V θ → (∀ z ∈ tsupport θ, χ z = 1) →
      (∫ z in V, θ z * H z) = -(∫ z in V, part j θ z * g z)

set_option maxHeartbeats 1200000 in
theorem strong_second (ho : IsOpen V) (hC : SmoothCoeff V C) (hχ : Test V χ)
    {a : ℝ} (ha : 0 < a) (hel : ∀ z ∈ V, ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (i : Idx) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u : ℕ → Z → ℝ} {d : Idx → ℕ → Scalar V} {r : ℕ → Scalar V}
      {g : Idx → Scalar V} {G : Scalar V},
      (∀ n, ContDiff ℝ ∞ (u n)) →
      (∀ n, ⇑(r n) =ᵐ[volume.restrict V] divergence C (u n)) →
      Tendsto r atTop (𝓝 G) →
      (∀ k n, ⇑(d k n) =ᵐ[volume.restrict V] part k (u n)) →
      (∀ k, Tendsto (d k) atTop (𝓝 (g k))) →
      ∀ j, LocalSecond χ i j (g i) G g u a B := by
  obtain ⟨B,hB,hb⟩ := second_estimate ho hC hχ ha hel i
  refine ⟨B,hB,?_⟩
  intro u d r g G hu hr hr' hd hd' j
  let s := fun n => (cutoff_mem ho hχ (hu n) i j).toLp _
  have hs (n) : ⇑(s n) =ᵐ[volume.restrict V] (fun z => χ z * part j (part i (u n)) z) :=
    (cutoff_mem ho hχ (hu n) i j).coeFn_toLp
  have hb' {v : Z → ℝ} (hv : ContDiff ℝ ∞ v) {F D : Scalar V} {Y : Idx → Scalar V}
      (hF : ⇑F =ᵐ[volume.restrict V] divergence C v)
      (hY : ∀ k, ⇑(Y k) =ᵐ[volume.restrict V] part k v)
      (hD : ⇑D =ᵐ[volume.restrict V] (fun z => χ z * part j (part i v) z)) :
      a^2 * ‖D‖^2 ≤ B * ((∑ k, ‖Y k‖^2) + ‖F‖^2) := by
    rw [← sq_coe hD,← jet_integral hY hF]
    exact hb _ hv (fun k => (memLp_congr_ae (hY k)).mp (Lp.memLp _))
      ((memLp_congr_ae hF).mp (Lp.memLp _)) j
  have hcs : CauchySeq s := by
    refine cauchy_square hd' hr' (B:=B) ha (fun n m => ?_)
    apply hb' (v:=u n - u m) ((hu n).sub (hu m)) (Y:=fun k => d k n - d k m)
    · filter_upwards [Lp.coeFn_sub (r n) (r m),hr n,hr m,ae_restrict_mem ho.measurableSet]
        with z hz hn hm hv
      rw [hz,Pi.sub_apply,hn,hm,divergence_sub (hu n) (hu m) hC hv]
    · intro k
      filter_upwards [Lp.coeFn_sub (d k n) (d k m),hd k n,hd k m] with z hz hn hm
      rw [hz,Pi.sub_apply,hn,hm,part_sub (hu n) (hu m)]
      rfl
    filter_upwards [Lp.coeFn_sub (s n) (s m),hs n,hs m] with z hz hn hm
    rw [hz,Pi.sub_apply,hn,hm,second_sub (hu n) (hu m),Pi.sub_apply,mul_sub]
  obtain ⟨H,hH⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨H,s,hs,hH,?_,?_⟩
  · exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hH.norm.pow 2))
      (tendsto_const_nhds.mul ((tendsto_finsetSum Finset.univ fun k _ => (hd' k).norm.pow 2).add
        (hr'.norm.pow 2))) (Eventually.of_forall fun n =>
          hb' (hu n) (hr n) (Y:=fun k => d k n) (fun k => hd k n) (hs n))
  intro θ hθ h1
  apply tendsto_nhds_unique (integral_limit hH hs hθ.memLp)
  refine (integral_limit (hd' i) (hd i) (hθ.partial j).memLp).neg.congr' ?_
  refine Eventually.of_forall fun n => ?_
  have h := hθ.ibp ho (f:=part i (u n)) (fun _ _ => part_smooth (hu n).contDiffAt i) j
  refine h.symm.trans (integral_congr_ae (Eventually.of_forall ?_))
  intro z
  by_cases ht : θ z = 0
  · simp only [ht,zero_mul]
  dsimp only
  rw [h1 z (subset_tsupport θ ht),one_mul]
  rfl

#print axioms strong_second
end PolarVolumes.LocalLift.Sobolev