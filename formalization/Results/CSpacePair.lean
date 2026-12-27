import Results.HomogeneousSpace
import Results.HomogeneousTranslation
import Mathlib.Analysis.Calculus.ContDiff.Convolution
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution RealInnerProductSpace
set_option synthInstance.maxSize 7000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 260000
variable {V W : Set Z} {χ φ : Z → ℝ}

def pairing (u : Scalar V) (φ : Z → ℝ) (h : Z) :=
  ∫ y, V.indicator (⇑u) y * φ (y - h)

lemma pairing_zero (ho : IsOpen V) (u : Scalar V) (φ : Z → ℝ) :
    pairing u φ 0 = ∫ y in V, φ y * u y := by
  unfold pairing
  simp only [sub_zero]
  rw [← integral_indicator (s:=V) ho.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ V <;> simp [hy,mul_comm]


lemma pairing_diff (ho : IsOpen V) (u : Scalar V) (ht : Test W φ) (h : Z) :
    DifferentiableAt ℝ (pairing u φ) h ∧
    ∀ i, realGrad (pairing u φ) h i = -pairing u (fun z => realGrad φ z i) h := by
  let g := fun z : Z => φ (-z)
  let L := (ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  have hs : ContDiff ℝ 1 g := (ht.smooth.comp contDiff_id.neg).of_le (by simp)
  have hc : HasCompactSupport g := ht.compact.comp_homeomorph (Homeomorph.neg Z)
  have hl : MemLp (V.indicator ⇑u) 2 volume :=
    (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr (Lp.memLp u)
  have hloc := hl.locallyIntegrable (by norm_num)
  have he : pairing u φ = V.indicator ⇑u ⋆[L,volume] g := by
    funext x
    rw [pairing, convolution_def]
    simp only [g,neg_sub]
    rfl
  rw [he]
  have hd := hc.hasFDerivAt_convolution_right L hloc hs h
  refine ⟨hd.differentiableAt, fun i => ?_⟩
  unfold realGrad
  rw [hd.fderiv, convolution_precompR_apply L hloc (hc.fderiv ℝ)
    (hs.continuous_fderiv one_ne_zero), convolution_def, pairing, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  change V.indicator ⇑u z * (fderiv ℝ g (h-z) (axis i)) = _
  have hg := ((ht.smooth.differentiable (by simp) (-(h-z))).hasFDerivAt.comp (h-z)
    (hasFDerivAt_id (𝕜:=ℝ) (h-z)).neg)
  rw [show fderiv ℝ g (h-z) = _ from hg.fderiv]
  simp

lemma liftTest (hw : W ⊆ V) (ht : Test W φ) : Test V φ :=
  ⟨ht.smooth,ht.compact,ht.inside.trans hw⟩

def readMass (ht : Test V φ) : (zeroSpace V) →L[ℝ] ℝ :=
  (innerSL ℝ (ht.memLp.toLp φ)).comp ((component none).comp (zeroSpace V).subtypeL)

lemma readMass_eq (ht : Test V φ) (Y : zeroSpace V) :
    readMass ht Y = ∫ z in V, φ z * Y.val none z := by
  change ⟪ht.memLp.toLp φ, Y.val none⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht.memLp.coeFn_toLp] with z hz
  rw [hz,Real.inner_apply]

theorem pairing_move (ho : IsOpen V) (hw : W ⊆ V) (hc : Test V χ)
    (h1 : ∀ z ∈ W, χ z = 1) (u : Scalar V) (F : Z → zeroSpace V)
    (hm : ∀ᶠ h in 𝓝 (0:Z), ⇑((F h).val none) =ᵐ[volume.restrict V]
      fun z => u (move χ h z) - u z) (ht : Test W φ) :
    (fun h => readMass (liftTest hw ht) (F h)) =ᶠ[𝓝 (0:Z)]
      fun h => pairing u φ h - pairing u φ 0 := by
  filter_upwards [localized_translation hc,hm] with h hh hm'
  obtain ⟨T,hT,_,_,_,_,hp,_⟩ := hh
  rw [eq_sub_iff_add_eq, pairing_zero ho, readMass_eq,
      ← integral_add (f:=fun z => φ z * ((F h).val none z)) (g:=fun z => φ z * u z) ((liftTest hw ht).memLp.integrable_mul (Lp.memLp ((F h).val none)))
        ((liftTest hw ht).memLp.integrable_mul (Lp.memLp u))]
  unfold pairing
  rw [← integral_add_right_eq_self (fun y => V.indicator ⇑u y * φ (y-h)) h]
  simp only [add_sub_cancel_right]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=V) (f:=fun z => V.indicator ⇑u (z+h) * φ z)
    (fun z hz => by rw [(liftTest hw ht).zero z hz,mul_zero])]
  apply integral_congr_ae
  filter_upwards [hm',ae_restrict_mem ho.measurableSet] with z hz hv
  by_cases hwz : z ∈ W
  · have he : move χ h z = z + h := by simp [move,h1 z hwz]
    have hz' : z+h ∈ V := by rw [← he, ← hT]; exact hp.symm.subset hv
    simp only [hz,he,indicator_of_mem hz']
    ring
  simp [ht.zero z hwz]



variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Listed from outermost to innermost derivative. -/
def mixed : List Idx → (Z → E) → Z → E
  | [], f => f
  | i::l, f => fun z => fderiv ℝ (mixed l f) z (axis i)

lemma mixed_test (ht : Test W φ) (l : List Idx) : Test W (mixed l φ) := by
  induction l with
  | nil => exact ht
  | cons i l ih => exact ih.partial i

lemma mixed_add (l : List Idx) (i : Idx) (f : Z → E) :
    mixed (l ++ [i]) f = mixed l (fun z => fderiv ℝ f z (axis i)) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [List.cons_append,mixed,ih]

lemma mixed_diff {f : Z → E} {n : ℕ} {z : Z} (hl : ContDiffAt ℝ (n:ℕ∞ω) f z)
    (l : List Idx) (hn : l.length ≤ n) :
    ContDiffAt ℝ ((n - l.length : ℕ) : ℕ∞ω) (mixed l f) z := by
  induction l with
  | nil => simpa [mixed] using hl
  | cons i l ih =>
    simp only [List.length_cons] at hn ⊢
    exact ((ih (by omega)).fderiv_right (by
      rw [← Nat.cast_succ,show (n-(l.length+1)).succ=n-l.length by omega])).clm_apply contDiffAt_const

theorem mixed_pair {f : Z → E} (hf : ContDiffAt ℝ 6 f 0)
    (L : E →L[ℝ] ℝ) (ho : IsOpen V) (u : Scalar V)
    (ht : Test W φ) (he : (fun h => L (f h)) =ᶠ[𝓝 (0:Z)]
      fun h => pairing u φ h - pairing u φ 0) (l : List Idx) (hl : l.length ≤ 6) :
    (fun h => L (mixed l f h)) =ᶠ[𝓝 (0:Z)] fun h =>
      (-1:ℝ)^l.length * pairing u (mixed l φ) h - (if l = [] then pairing u φ 0 else 0) := by
  induction l with
  | nil => simpa [mixed] using he
  | cons i l ih =>
    simp only [List.length_cons] at hl
    have hD := mixed_diff (n:=6) hf l (by omega)
    filter_upwards [(ih (by omega)).fderiv (𝕜:=ℝ), hD.eventually (by simp)] with z hz hdz
    have hdz' := hdz.differentiableAt (by exact_mod_cast (show 6-l.length ≠ 0 by omega))
    have h1 := (L.hasFDerivAt.comp z hdz'.hasFDerivAt).fderiv
    have hd := pairing_diff ho u (mixed_test ht l) z
    have h2 := ((hd.1.hasFDerivAt.const_mul ((-1:ℝ)^l.length)).sub_const
      (if l = [] then pairing u φ 0 else 0)).fderiv
    rw [show (fun h => L (mixed l f h)) = L ∘ mixed l f from rfl,h1,h2] at hz
    have hh := DFunLike.congr_fun hz (axis i)
    simp only [List.length_cons,pow_succ,List.cons_ne_nil,ite_false,sub_zero,mixed]
    have hh' := hd.2 i
    unfold realGrad at hh'
    simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul] at hh
    rw [hh,hh']
    ring

#print axioms pairing_diff
#print axioms pairing_move
#print axioms mixed_pair
end PolarVolumes.LocalLift.Sobolev.Dirichlet
