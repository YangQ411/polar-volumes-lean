import Results.InteriorNested
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Mat4} {u θ χ η : Z → ℝ}

variable {U : Set Z}

lemma local_sq_bound (hUV : U ⊆ V)
    {f : ℕ → Scalar V} {v : Scalar V} (hf : Tendsto f atTop (𝓝 v))
    {m : ℕ → ℝ} {M : ℝ} (hm : Tendsto m atTop (𝓝 M))
    (h : ∀ n, (∫ z in U, (f n z)^2) ≤ m n) :
    (∫ z in U, (v z)^2) ≤ M := by
  have hμ : volume.restrict U ≤ volume.restrict V := Measure.restrict_mono hUV le_rfl
  let r := fun w : Scalar V => ((Lp.memLp w).mono_measure hμ).toLp (⇑w)
  have he (w : Scalar V) : ⇑(r w) =ᵐ[volume.restrict U] w :=
    ((Lp.memLp w).mono_measure hμ).coeFn_toLp
  have hd (w y : Scalar V) : ‖r w - r y‖^2 ≤ ‖w - y‖^2 := by
    have hv : ⇑(r w - r y) =ᵐ[volume.restrict U] (w - y : Scalar V) := by
      filter_upwards [Lp.coeFn_sub (r w) (r y),he w,he y,ae_mono hμ (Lp.coeFn_sub w y)]
        with z h₁ h₂ h₃ h₄
      rw [h₁,h₄,Pi.sub_apply,Pi.sub_apply,h₂,h₃]
    rw [← sq_coe hv,← sq_coe (f:=w-y) EventuallyEq.rfl]
    exact integral_mono_measure hμ (Eventually.of_forall fun _ => sq_nonneg _)
      (Lp.memLp _).integrable_sq
  have hc : Continuous r := by
    apply LipschitzWith.continuous (K:=1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]
    exact le_of_sq_le_sq (hd _ _) (norm_nonneg _)
  rw [sq_coe (he v)]
  apply le_of_tendsto_of_tendsto (((hc.tendsto _).comp hf).norm.pow 2) hm
  exact Eventually.of_forall fun n => by simpa only [sq_coe (he (f n)),Function.comp_apply] using h n

/-- Local first and second derivative estimates with no unknown gradient on the right. -/
def QuantitativeH2 (U : Set Z) (a M : ℝ) (v G : Scalar V) (g : Idx → Scalar V)
    (u : ℕ → Z → ℝ) (η : Z → ℝ) : Prop :=
  (∀ i, (∫ z in U, (g i z)^2) ≤ M * (‖v‖^2 + ‖G‖^2)) ∧
  ∀ i j, ∃ (H : Scalar V) (s : ℕ → Scalar V),
    (∀ n, ⇑(s n) =ᵐ[volume.restrict V] (fun z => η z * part j (part i (u n)) z)) ∧
    Tendsto s atTop (𝓝 H) ∧
    a^2 * ‖H‖^2 ≤ M * (‖v‖^2 + ‖G‖^2) ∧
    ∀ θ, Test V θ → (∀ z ∈ tsupport θ, η z = 1) →
      (∫ z in V, θ z * H z) = -(∫ z in V, part j θ z * g i z)

set_option maxHeartbeats 1800000 in
theorem graph_estimate (huo : IsOpen U) (hUV : U ⊆ V) (ho : IsOpen V)
    (hC : SmoothCoeff V C) (hχ : Test V χ) (h1 : ∀ z ∈ U, χ z = 1) (hη : Test U η)
    {a : ℝ} (ha : 0 < a) (hel : ∀ z ∈ V, ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {v G : Scalar V} {u : ℕ → Z → ℝ}, StrongLift V C v G u →
      ∃ (g : Idx → Scalar V) (d : Idx → ℕ → Scalar V) (r : ℕ → Scalar V),
        WeakFirst v g ∧ WeakDiv C g G ∧ (∀ n, ContDiff ℝ ∞ (u n)) ∧
        (∀ n, ⇑(r n) =ᵐ[volume.restrict V] divergence C (u n)) ∧ Tendsto r atTop (𝓝 G) ∧
        (∀ i n, ⇑(d i n) =ᵐ[volume.restrict V] part i (u n)) ∧ (∀ i, Tendsto (d i) atTop (𝓝 (g i))) ∧
        QuantitativeH2 U a M v G g u η := by
  obtain ⟨B,hB,hb⟩ := gradient_control huo hUV ho hC hχ h1 ha hel
  choose D hD hd using hessian_control huo hUV ho hC hχ h1 hη ha hel
  let M := B + ∑ i, D i
  have hs : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD i
  refine ⟨M,add_nonneg hB hs,?_⟩
  intro v G u h
  obtain ⟨g,m,r,d,hg,hG,hu,hm,hm',hr,hr',he,he'⟩ := h
  have hi (n) := (memLp_congr_ae (hm n)).mp (Lp.memLp _)
  have hj (n) := (memLp_congr_ae (hr n)).mp (Lp.memLp _)
  have hk (n i) : MemLp (part i (u n)) 2 (volume.restrict V) :=
    (memLp_congr_ae (he i n)).mp (Lp.memLp _)
  have ht := (hm'.norm.pow 2).add (hr'.norm.pow 2)
  have hh : 0 ≤ ‖v‖^2 + ‖G‖^2 := by positivity
  refine ⟨g,d,r,hg,hG,hu,hr,hr',he,he',?_,?_⟩
  · intro i
    apply le_trans _ (mul_le_mul_of_nonneg_right (show B ≤ M from le_add_of_nonneg_right hs) hh)
    apply local_sq_bound hUV (he' i) (ht.const_mul B)
    intro n
    have eq : (∫ z in U, (d i n z)^2) = ∫ z in U, (part i (u n) z)^2 :=
      by
        have hp : ⇑(d i n) =ᵐ[volume.restrict U] part i (u n) :=
          ae_mono (Measure.restrict_mono hUV le_rfl) (he i n)
        apply integral_congr_ae
        filter_upwards [hp] with z hz using congrArg (· ^ 2) hz
    rw [eq]
    simpa only [sq_coe (hm n),sq_coe (hr n)] using hb _ (hu n) (hi n) (hj n) i
  intro i j
  have hη' : Test V η := ⟨hη.smooth,hη.compact,hη.inside.trans hUV⟩
  obtain ⟨_,_,hsec⟩ := strong_second ho hC hη' ha hel i
  obtain ⟨H,s,hS,ht',_,hw⟩ := hsec hu hr hr' he he' j
  refine ⟨H,s,hS,ht',?_,hw⟩
  have hdM : D i ≤ M := (Finset.single_le_sum (f:=D) (fun i _ => hD i)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left hB)
  apply le_trans _ (mul_le_mul_of_nonneg_right hdM hh)
  apply le_of_tendsto_of_tendsto ((ht'.norm.pow 2).const_mul (a^2)) (ht.const_mul (D i))
  exact Eventually.of_forall fun n => by
    simpa only [sq_coe (hm n),sq_coe (hr n),sq_coe (hS n)] using
      hd i _ (hu n) (hi n) (hj n) (hk n) j

#print axioms local_sq_bound
#print axioms graph_estimate
end PolarVolumes.LocalLift.Sobolev
