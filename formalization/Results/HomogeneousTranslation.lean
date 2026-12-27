import Results.SobolevSecondInterior
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.ContDiff.RCLike
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option maxHeartbeats 1000000
variable {V : Set Z} {χ : Z → ℝ}

def move (χ : Z → ℝ) (h z : Z) : Z := z + χ z • h

def jac (χ : Z → ℝ) (h z : Z) : Z →L[ℝ] Z :=
  ContinuousLinearMap.id ℝ Z + (fderiv ℝ χ z).smulRight h

theorem move_deriv (ht : Test V χ) (h z : Z) :
    HasFDerivAt (move χ h) (jac χ h z) z :=
  (hasFDerivAt_id z).add (((ht.smooth.differentiable (by simp)) z).hasFDerivAt.smul_const h)

theorem move_smooth (ht : Test V χ) :
    ContDiff ℝ ∞ (fun p : Z × Z => move χ p.1 p.2) :=
  contDiff_snd.add ((ht.smooth.comp contDiff_snd).smul contDiff_fst)

theorem move_fixed (_ht : Test V χ) (h : Z) {z : Z} (hz : z ∉ tsupport χ) :
    move χ h z = z := by
  have hu : χ z = 0 := by
    by_contra hn
    exact hz (subset_tsupport χ hn)
  simp [move,hu]

lemma close_to_identity {f : Z → Z} {K : ℝ≥0} (hK : K < 1)
    (h : ∀ x y, ‖f x - f y - (x-y)‖ ≤ (K:ℝ) * ‖x-y‖) :
    ∃ T : Z ≃ₜ Z, (T : Z → Z) = f := by
  let I := ContinuousLinearEquiv.refl ℝ Z
  have ha : ApproximatesLinearOn f (I : Z →L[ℝ] Z) univ K := fun x _ y _ => h x y
  have hc : K < ‖(I.symm : Z →L[ℝ] Z)‖₊⁻¹ := by
    change K < ‖ContinuousLinearMap.id ℝ Z‖₊⁻¹
    simpa using hK
  exact ⟨ha.toHomeomorph f (.inr hc),rfl⟩

lemma jac_equiv {K : ℝ≥0} (hl : LipschitzWith K χ)
    {h : Z} (hs : K * ‖h‖₊ < 1) (z : Z) :
    ∃ L : Z ≃L[ℝ] Z, (L : Z →L[ℝ] Z) = jac χ h z := by
  obtain ⟨T,hT⟩ := close_to_identity (f:=jac χ h z) hs (by
    intro x y
    rw [← map_sub]
    change ‖x-y + fderiv ℝ χ z (x-y) • h - (x-y)‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,NNReal.coe_mul,coe_nnNorm]
    have hb : ‖fderiv ℝ χ z‖ ≤ (K:ℝ) := norm_fderiv_le_of_lipschitz ℝ hl
    have hi := (fderiv ℝ χ z).le_of_opNorm_le hb (x-y)
    exact le_trans (mul_le_mul_of_nonneg_right hi (norm_nonneg h)) (by exact le_of_eq (mul_right_comm _ _ _)))
  have hi : Function.Bijective (jac χ h z).toLinearMap := by
    change Function.Bijective (jac χ h z)
    rw [← hT]
    exact T.bijective
  exact ⟨(LinearEquiv.ofBijective (jac χ h z).toLinearMap hi).toContinuousLinearEquiv,rfl⟩

theorem localized_translation (ht : Test V χ) :
    ∀ᶠ h in 𝓝 (0:Z), ∃ T : Z ≃ₜ Z,
      (T : Z → Z) = move χ h ∧ ContDiff ℝ ∞ (T : Z → Z) ∧ ContDiff ℝ ∞ (T.symm : Z → Z) ∧
      (∀ z, ∃ L : Z ≃L[ℝ] Z, (L : Z →L[ℝ] Z) = jac χ h z) ∧
      (∀ z ∉ tsupport χ, T z = z) ∧ T ⁻¹' V = V ∧ T '' V = V := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ht.compact ht.smooth (by simp)
  have he : ∀ᶠ h in 𝓝 (0:Z), K * ‖h‖₊ < 1 :=
    (continuousAt_const.mul continuous_nnNorm.continuousAt).eventually
      (gt_mem_nhds (by simp))
  filter_upwards [he] with h hs
  obtain ⟨T,hT⟩ := close_to_identity (f:=move χ h) hs (by
    intro x y
    rw [show move χ h x - move χ h y - (x-y) = (χ x - χ y) • h by
      rw [sub_smul]; unfold move; abel]
    rw [norm_smul,NNReal.coe_mul,coe_nnNorm]
    exact le_trans (mul_le_mul_of_nonneg_right (hK.norm_sub_le x y) (norm_nonneg h))
      (by exact le_of_eq (mul_right_comm _ _ _)))
  have hd : ContDiff ℝ ∞ (T : Z → Z) := by
    rw [hT]
    exact contDiff_id.add (ht.smooth.smul contDiff_const)
  have heq := jac_equiv hK hs
  have hf : ∀ z ∉ tsupport χ, T z = z := by
    rw [hT]
    exact fun z hz => move_fixed ht h hz
  have hp : T ⁻¹' V = V := by
    ext z
    change T z ∈ V ↔ z ∈ V
    constructor
    · intro hz
      by_contra hn
      rw [hf z (fun hz => hn (ht.inside hz))] at hz
      exact hn hz
    intro hz
    by_contra hn
    exact hn ((T.injective (hf (T z) (fun hu => hn (ht.inside hu)))).symm ▸ hz)
  refine ⟨T,hT,hd,?_,heq,hf,hp,?_⟩
  · choose L hL using heq
    apply T.contDiff_symm (f₀':=L) _ hd
    intro z
    rw [hT,hL]
    exact move_deriv ht h z
  calc
    T '' V = T '' (T ⁻¹' V) := congrArg (Set.image T) hp.symm
    _ = V := Set.image_preimage_eq_of_subset (by simp [T.surjective.range_eq])

theorem test_difference (ht : Test V χ) (h : Z) {u : Z → ℝ} (hu : ContDiff ℝ ∞ u) :
    Test V (fun z => u (move χ h z) - u z) := by
  have hs : tsupport (fun z => u (move χ h z) - u z) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hn
    exact hz (by simp [move_fixed ht h hn])
  have hd : ContDiff ℝ ∞ (move χ h) :=
    contDiff_id.add (ht.smooth.smul contDiff_const)
  exact ⟨(hu.comp hd).sub hu,ht.compact.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans ht.inside⟩

theorem test_pullback {T : Z ≃ₜ Z} (hd : ContDiff ℝ ∞ (T : Z → Z)) (hp : T ⁻¹' V = V)
    {u : Z → ℝ} (hu : Test V u) : Test V (u ∘ T) := by
  have hs : tsupport (u ∘ T) ⊆ T ⁻¹' tsupport u := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage T.continuous)
    exact fun z hz => subset_tsupport u hz
  exact ⟨hu.smooth.comp hd,(T.isCompact_preimage.mpr hu.compact).of_isClosed_subset
    (isClosed_tsupport _) hs,hs.trans ((preimage_mono hu.inside).trans hp.subset)⟩

theorem cutoff_translation (ho : IsOpen V) {x : Z} (hx : x ∈ V) :
    ∃ χ, Test V χ ∧ ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ V ∧
      (∀ h, ∀ z ∈ Metric.closedBall x r, move χ h z = z + h) ∧
      ∀ᶠ h in 𝓝 (0:Z), ∃ T : Z ≃ₜ Z,
        (T : Z → Z) = move χ h ∧ ContDiff ℝ ∞ (T : Z → Z) ∧ ContDiff ℝ ∞ (T.symm : Z → Z) ∧
        (∀ z, ∃ L : Z ≃L[ℝ] Z, (L : Z →L[ℝ] Z) = jac χ h z) ∧
        (∀ z ∉ tsupport χ, T z = z) ∧ T ⁻¹' V = V ∧ T '' V = V := by
  obtain ⟨χ,ht,r,hr,hi,hv⟩ := cutoff_at ho hx
  refine ⟨χ,ht,r,hr,hi,?_,localized_translation ht⟩
  intro h z hz
  simp [move,hv z hz]

#print axioms test_difference
#print axioms test_pullback
#print axioms cutoff_translation

#print axioms localized_translation

end PolarVolumes.LocalLift.Sobolev.Dirichlet
