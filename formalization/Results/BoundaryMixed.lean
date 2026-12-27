import Results.BoundaryTransfer

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Input Set Matrix MeasureTheory Filter Linearization.Model
open scoped ContDiff MatrixOrder Topology RealInnerProductSpace

variable {K s : Set Plane} (U : Barrier K) (T : Plane ≃ₗ[ℝ] Plane)
    (q₀ : Plane) (S : Plane → Mat₂) (hs : IsOpen s) (hk : s ∩ sector T q₀ ⊆ K)
    (hN : ∀ q ∈ s ∩ sector T q₀, q ∈ interior K →
      dualMatrix U.g q = (linearPart T)ᵀ *
        ((diagonal (corner T q₀ q))⁻¹ + S (corner T q₀ q)) * linearPart T)
    (W : Plane → DualPlane →L[ℝ] ℂ)
    (hf : ∀ q ∈ interior K, ∀ α, ‖W q α‖^2 = cotNorm (fderiv ℝ U.g q) α)
    (u v : tests)

include hs hk hN hf in
/-- Mixed energy density for the actual factor. The pairing on complex-valued
weighted derivatives is the real inner product. -/
theorem energy_bridge_pair :
    ∀ᵐ q ∂volume.restrict (s ∩ sector T q₀),
      RegularAt T q₀ S (dualMatrix U.g) u.val v.val q ∧
      qPair (dualMatrix U.g) u.val v.val q =
        ⟪W q (fderiv ℝ u.val q), W q (fderiv ℝ v.val q)⟫ := by
  have hi : ∀ᵐ q ∂volume.restrict (s ∩ sector T q₀), q ∈ interior K :=
    ae_mono (Measure.restrict_mono hk le_rfl) (Oscillation.ae_inside U.convex)
  have E := energy_bridge U T q₀ S hs hk hN W hf
  filter_upwards [hi,E u,E v,E (u+v)] with q hq hu hv hsum
  refine ⟨⟨hu.1.1,hv.1.1,hu.1.2.2⟩,?_⟩
  have hd : fderiv ℝ (u+v).val q = fderiv ℝ u.val q + fderiv ℝ v.val q :=
    (hu.1.1.hasFDerivAt.add hv.1.1.hasFDerivAt).fderiv
  have he : baseGrad (u+v).val q = baseGrad u.val q + baseGrad v.val q := by
    ext i
    rw [baseGrad,hd]
    rfl
  have hh := (dual_pos U q hq).inv.isHermitian
  change ((dualMatrix U.g q)⁻¹)ᴴ = _ at hh
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  have sym : qPair (dualMatrix U.g) v.val u.val q =
      qPair (dualMatrix U.g) u.val v.val q := by
    have e : (dualMatrix U.g q)⁻¹ 1 0 = (dualMatrix U.g q)⁻¹ 0 1 :=
      congrArg (fun m : Mat₂ => m 0 1) hh
    simp only [qPair, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e]
    ring
  have eq := hsum.2
  rw [hd,map_add,norm_add_sq_real,← hu.2,← hv.2] at eq
  unfold qPair at eq sym ⊢
  rw [he,Matrix.mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,sym] at eq
  linarith only [eq]

include hs hk hN hf in
theorem lifted_pair_ae :
    ∀ᵐ w ∂volume.restrict (liftPoint T q₀ ⁻¹' s),
      liftedPair S (u.val ∘ liftPoint T q₀) (v.val ∘ liftPoint T q₀) w =
      ⟪W (liftPoint T q₀ w) (fderiv ℝ u.val (liftPoint T q₀ w)),
        W (liftPoint T q₀ w) (fderiv ℝ v.val (liftPoint T q₀ w))⟫ := by
  have h := energy_bridge_pair U T q₀ S hs hk hN W hf u v
  filter_upwards [liftPoint_ae T q₀ hs.measurableSet h,ae_restrict_of_ae diag_y_ne_ae] with w hw hd
  exact (qPair_point T q₀ S (dualMatrix U.g) u.val v.val w hd hw.1).trans hw.2

include hs hk hN hf in
theorem energy_bridge_integral (hw : Continuous W) :
    (∫ w in liftPoint T q₀ ⁻¹' s,
      liftedPair S (u.val ∘ liftPoint T q₀) (v.val ∘ liftPoint T q₀) w) =
    areaFactor T * ∫ q in s ∩ sector T q₀,
      ⟪W q (fderiv ℝ u.val q),W q (fderiv ℝ v.val q)⟫ := by
  have h := energy_bridge_pair U T q₀ S hs hk hN W hf u v
  have hc (a : tests) : Continuous (fun q => W q (fderiv ℝ a.val q)) :=
    hw.clm_apply ((tests_smooth a).continuous_fderiv (by simp))
  have eq : qPair (dualMatrix U.g) u.val v.val =ᵐ[volume.restrict (s ∩ sector T q₀)]
      fun q => ⟪W q (fderiv ℝ u.val q),W q (fderiv ℝ v.val q)⟫ := h.mono fun _ he => he.2
  have hm : AEStronglyMeasurable (qPair (dualMatrix U.g) u.val v.val)
      (volume.restrict (s ∩ sector T q₀)) :=
    ((hc u).inner (𝕜:=ℝ) (hc v)).aestronglyMeasurable.congr eq.symm
  rw [qPair_integral T q₀ S (dualMatrix U.g) u.val v.val hs.measurableSet
      (h.mono fun _ he => he.1) hm,integral_congr_ae eq]

#print axioms energy_bridge_pair
#print axioms lifted_pair_ae
#print axioms energy_bridge_integral
end PolarVolumes.LocalLift
