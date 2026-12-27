import Results.SobolevSource
import Results.BoundaryMixed
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore Transverse Input
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 7000
set_option synthInstance.maxHeartbeats 200000

variable {K s : Set Plane} (U : Barrier K) (T : Plane ≃ₗ[ℝ] Plane)
    (q₀ : Plane) (S : Plane → Mat₂) (hs : IsOpen s) (hK : s ∩ sector T q₀ ⊆ K)
    (hK' : K ∩ s ⊆ sector T q₀)
    (hN : ∀ q ∈ s ∩ sector T q₀, q ∈ interior K →
      dualMatrix U.g q = (linearPart T)ᵀ *
        ((Matrix.diagonal (corner T q₀ q))⁻¹ + S (corner T q₀ q)) * linearPart T)
    (hk : IsCompact K) (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ q ∈ interior K, ∀ α, ‖W q α‖^2 = cotNorm (fderiv ℝ U.g q) α)


include hs hK hK' in
lemma supported_integral (F : Plane → ℝ) (hF : ∀ q ∉ s, F q = 0) :
    (∫ q in s ∩ sector T q₀, F q) = ∫ q in K, F q := by
  have he : s ∩ sector T q₀ = s ∩ K := by
    ext q
    exact ⟨fun h => ⟨h.1,hK h⟩,fun h => ⟨h.1,hK' ⟨h.2,h.1⟩⟩⟩
  rw [he, ← Measure.restrict_restrict hs.measurableSet]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hF

include hK' in
theorem supported_mass (G : Model.L K ℝ) (θ : tests) (ht : tsupport θ.val ⊆ s) :
    (∫ z in domain T q₀ s, θ.val (liftPoint T q₀ z) * pull T q₀ hs hK G z) =
    areaFactor T * ⟪G,A hk θ⟫ := by
  let F := fun q => θ.val q * G q
  have hm : AEStronglyMeasurable F (volume.restrict (s ∩ sector T q₀)) :=
    (tests_smooth θ).continuous.aestronglyMeasurable.mul (Lp.stronglyMeasurable G).aestronglyMeasurable
  have hz : ∀ q ∉ s, F q = 0 := by
    intro q hq
    have he : θ.val q = 0 := by
      by_contra hn
      exact hq (ht (subset_tsupport _ hn))
    simp [F,he]
  calc
    _ = ∫ z in liftPoint T q₀ ⁻¹' s, F (liftPoint T q₀ z) := by
      apply integral_congr_ae
      filter_upwards [pull_value T q₀ hs hK G] with z he
      rw [he]
      rfl
    _ = _ := by
      rw [liftPoint_integral T q₀ hs.measurableSet F hm,smul_eq_mul,
        supported_integral T q₀ hs hK hK' F hz,L2.inner_def]
      congr 1
      apply integral_congr_ae
      have he : ⇑(A hk θ) =ᵐ[volume.restrict K] θ.val :=
        realize_ae hk tests.subtype (fun u => (tests_smooth u).continuous) θ
      filter_upwards [he] with q hq
      simp [F,hq,Real.inner_apply,mul_comm]

include hs hK hK' hN hf in
theorem supported_pair (θ v : tests) (ht : tsupport θ.val ⊆ s) :
    (∫ z in domain T q₀ s,
        liftedPair S (θ.val ∘ liftPoint T q₀) (v.val ∘ liftPoint T q₀) z) =
      areaFactor T * ⟪derivL W hk hw v,derivL W hk hw θ⟫ := by
  unfold domain
  rw [energy_bridge_integral U T q₀ S hs hK hN W hf θ v hw]
  congr 1
  rw [supported_integral T q₀ hs hK hK',real_inner_comm,L2.inner_def]
  · apply integral_congr_ae
    have he (u : tests) : ⇑(derivL W hk hw u) =ᵐ[volume.restrict K] differential W u :=
      realize_ae hk (differential W) (smooth_differential W hw) u
    filter_upwards [he θ,he v] with q hθ hv
    rw [hθ,hv]
    rfl
  · intro q hq
    have hd : fderiv ℝ θ.val q = 0 := by
      by_contra hn
      exact hq (ht (tsupport_fderiv_subset ℝ (subset_tsupport _ hn)))
    simp [hd]

lemma mixed_snd (x y : space hk W hw) :
    energy (J hk W hw) x y = ⟪x.val.snd,y.val.snd⟫ := by
  change ⟪x.val,y.val⟫ - ⟪x.val.fst,y.val.fst⟫ = _
  rw [WithLp.prod_inner_apply]
  change ⟪x.val.fst,y.val.fst⟫ + ⟪x.val.snd,y.val.snd⟫ - ⟪x.val.fst,y.val.fst⟫ = _
  rw [add_sub_cancel_left]

#print axioms supported_mass
#print axioms supported_pair
#print axioms mixed_snd
end PolarVolumes.LocalLift.Sobolev
