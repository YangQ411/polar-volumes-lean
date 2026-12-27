import Results.CSpaceFour
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution RealInnerProductSpace
set_option synthInstance.maxSize 7000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 260000
variable {V W : Set Z} {χ φ : Z → ℝ}


lemma zero_mem (ho : IsOpen V) (u : Scalar V) : MemLp (V.indicator ⇑u) 2 volume :=
  (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr (Lp.memLp u)

lemma pairing_smooth (ho : IsOpen V) (u : Scalar V) (ht : Test W φ) :
    ContDiff ℝ ∞ (pairing u φ) := by
  let g := fun z : Z => φ (-z)
  let L := (ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  have hs : ContDiff ℝ ∞ g := ht.smooth.comp contDiff_id.neg
  have hc : HasCompactSupport g := ht.compact.comp_homeomorph (Homeomorph.neg Z)
  have he : pairing u φ = V.indicator ⇑u ⋆[L,volume] g := by
    funext x
    rw [pairing, convolution_def]
    simp only [g,neg_sub]
    rfl
  rw [he]
  exact hc.contDiff_convolution_right L ((zero_mem ho u).locallyIntegrable (by norm_num)) hs

lemma mixed_pairing (ho : IsOpen V) (u : Scalar V) (ht : Test W φ) (l : List Idx) :
    mixed l (pairing u φ) = fun h => (-1:ℝ)^l.length * pairing u (mixed l φ) h := by
  induction l with
  | nil => simp [mixed]
  | cons i l ih =>
    funext h
    have hd := pairing_diff ho u (mixed_test ht l) h
    simp only [mixed,ih,List.length_cons,pow_succ]
    rw [(hd.1.hasFDerivAt.const_mul ((-1:ℝ)^l.length)).fderiv,smul_apply,smul_eq_mul]
    have hh := hd.2 i
    unfold realGrad at hh
    rw [hh]
    ring

lemma shifted_test (ht : Test W φ) (h : Z) (hi : ∀ z ∈ W, z + h ∈ V) :
    Test V (fun z => φ (z-h)) := by
  have hc : HasCompactSupport (fun z => φ (z-h)) :=
    ht.compact.comp_homeomorph (Homeomorph.subRight h)
  refine ⟨ht.smooth.comp (contDiff_id.sub contDiff_const),hc,?_⟩
  have he : tsupport (fun z => φ (z-h)) ⊆ (fun z => z-h) ⁻¹' tsupport φ := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_id.sub continuous_const))
    exact fun z hz => subset_tsupport φ hz
  intro z hz
  simpa using hi (z-h) (ht.inside (he hz))

lemma mixed_shift (ht : ContDiff ℝ ∞ φ) (h : Z) (l : List Idx) :
    mixed l (fun z => φ (z-h)) = fun z => mixed l φ (z-h) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext z
    have hd := ((mixed_smooth ht l).differentiable (by simp) (z-h)).hasFDerivAt
    have he := (hd.comp z ((hasFDerivAt_id (𝕜:=ℝ) z).sub_const h)).fderiv
    simp only [mixed,ih]
    exact DFunLike.congr_fun he (axis i)

lemma mixed_spatial (ho : IsOpen V) {S : Set Z} (ht : Test S φ) (l : List Idx)
    {u v : Scalar V} (hd : Spatial W u l v) (h : Z) (hi : ∀ z ∈ S, z+h ∈ W) :
    mixed l (pairing u φ) h = pairing v φ h := by
  have he (w : Scalar V) (g : Z → ℝ) : pairing w g h = pairing w (fun z => g (z-h)) 0 := by
    simp [pairing]
  simp only [mixed_pairing ho u ht]
  rw [he u, he v,pairing_zero ho,pairing_zero ho,
    hd _ (shifted_test ht h hi),mixed_shift ht.smooth]

lemma scalar_l1 (hv : volume V ≠ ⊤) (u : Scalar V) :
    (∫ z in V, ‖u z‖) ≤ Real.sqrt (volume.real V) * ‖u‖ := by
  have : IsFiniteMeasure (volume.restrict V) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hv⟩
  have hm := Lp.memLp u
  have h1 : MemLp (fun _ : Z => (1:ℝ)) 2 (volume.restrict V) := memLp_const 1
  have hh := (Real.le_norm_self _).trans (norm_inner_le_norm (𝕜:=ℝ) (h1.toLp _) (hm.norm.toLp _))
  rw [L2.inner_def] at hh
  have he : (∫ z in V, ‖u z‖) = ∫ z in V, ⟪(h1.toLp _ z),hm.norm.toLp _ z⟫ := by
    apply integral_congr_ae
    filter_upwards [h1.coeFn_toLp,hm.norm.coeFn_toLp] with z hz hz'
    rw [hz,hz',Real.inner_apply,one_mul]
  rw [he]
  refine hh.trans_eq ?_
  rw [Lp.norm_toLp,Lp.norm_toLp,Lp.norm_def u,eLpNorm_const' _ (by norm_num) (by norm_num),
    eLpNorm_norm (f:=⇑u) (hf:=hm.aestronglyMeasurable)]
  simp [ENNReal.toReal_rpow,Real.sqrt_eq_rpow,Measure.real]

lemma pairing_l1 (ho : IsOpen V) (hv : volume V ≠ ⊤) (u : Scalar V) (ht : Test W φ) :
    Integrable (fun z => ‖pairing u φ z‖) ∧
    (∫ z, ‖pairing u φ z‖) ≤ Real.sqrt (volume.real V) * ‖u‖ * (∫ z, ‖φ z‖) := by
  have : IsFiniteMeasure (volume.restrict V) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hv⟩
  have hu : Integrable (V.indicator ⇑u) := (integrable_indicator_iff ho.measurableSet).mpr
    ((Lp.memLp u).integrable (by norm_num))
  let L := (ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  let g := fun z : Z => ‖φ (-z)‖
  let f := fun z : Z => ‖V.indicator ⇑u z‖
  have hφ : Integrable φ := ht.smooth.continuous.integrable_of_hasCompactSupport ht.compact
  have hg : Integrable g := hφ.norm.comp_neg
  have hf : Integrable f := hu.norm
  have hi := hf.integrable_convolution L hg
  have he (x : Z) : ‖pairing u φ x‖ ≤ (f ⋆[L,volume] g) x := by
    rw [pairing,convolution_def]
    apply (norm_integral_le_integral_norm _).trans_eq
    simp only [norm_mul,g,neg_sub]
    rfl
  have hm : Integrable (fun x => ‖pairing u φ x‖) :=
    hi.mono' (pairing_smooth ho u ht).continuous.norm.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [norm_norm];exact he z)
  refine ⟨hm,(integral_mono hm hi he).trans ?_⟩
  rw [integral_convolution L hf hg]
  change (∫ z, ‖V.indicator ⇑u z‖) * (∫ z, ‖φ (-z)‖) ≤ _
  have he' : (fun z => ‖V.indicator ⇑u z‖) = V.indicator (fun z => ‖u z‖) := by
    funext z
    by_cases hz : z ∈ V <;> simp [hz]
  rw [he',integral_indicator ho.measurableSet,integral_neg_eq_self (fun z => ‖φ z‖)]
  exact mul_le_mul_of_nonneg_right (scalar_l1 hv u) (integral_nonneg fun _ => norm_nonneg _)

#print axioms pairing_smooth
#print axioms pairing_l1
#print axioms mixed_spatial

lemma mixed_append (l a : List Idx) (f : Z → ℝ) :
    mixed (l ++ a) f = mixed l (mixed a f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,mixed,ih]

def Seven (W : Set Z) (B : ℝ) (u : Scalar V) := ∀ l : List Idx, l.length ≤ 7 →
    ∃ v : Scalar V, Spatial W u l v ∧ ‖v‖ ≤ B

theorem test_bound (ho : IsOpen V) (hv : volume V ≠ ⊤) {S : Set Z}
    (hs : IsOpen S) (hc : Test S χ) (hp : χ 0 = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : Set Z) (B : ℝ) (u : Scalar V), Seven W B u →
      ∀ (R : Set Z) (φ : Z → ℝ), Test R φ → (∫ z, ‖φ z‖) = 1 →
      ∀ (x : Z), (∀ z ∈ R, ∀ h ∈ S, z + (x+h) ∈ W) →
      ∀ (a : List Idx), a.length ≤ 3 → ‖mixed a (pairing u φ) x‖ ≤ C * B := by
  obtain ⟨C,hC,h⟩ := cutoff_point hc hp
  refine ⟨C * Real.sqrt (volume.real V),mul_nonneg hC (Real.sqrt_nonneg _),?_⟩
  intro W B u hu R φ ht hn x hx a ha
  let f := mixed a (pairing u φ)
  have hf : ContDiff ℝ ∞ f := mixed_smooth (pairing_smooth ho u ht) a
  rw [mul_assoc]
  suffices h' : LocalBudget S 4 (Real.sqrt (volume.real V) * B) (fun z => f (z-(-x))) by
    simpa [f] using h _ (hf.comp (contDiff_id.sub contDiff_const)) _ h'
  intro l hl
  obtain ⟨v,hd,hv'⟩ := hu (l++a) (by simp; omega)
  obtain ⟨hi,hb⟩ := pairing_l1 ho hv v ht
  have he : (fun z => ‖mixed l (fun z => f (z-(-x))) z‖) =ᵐ[volume.restrict S]
      fun z => ‖pairing v φ (z+x)‖ := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with z hz
    rw [mixed_shift hf]
    simp only [sub_neg_eq_add]
    unfold f
    rw [← mixed_append, mixed_spatial ho ht _ hd _ (fun y hy => by
      rw [add_comm z]; exact hx y hy z hz)]
  have hi' : Integrable (fun z => ‖pairing v φ (z+x)‖) := hi.comp_add_right x
  refine ⟨hi'.restrict.congr he.symm,?_⟩
  rw [integral_congr_ae he]
  apply (setIntegral_le_integral hi' (Eventually.of_forall fun _ => norm_nonneg _)).trans
  rw [integral_add_right_eq_self (fun z => ‖pairing v φ z‖)]
  rw [hn,mul_one] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hv' (Real.sqrt_nonneg _))

#print axioms test_bound
end PolarVolumes.LocalLift.Sobolev.Dirichlet
