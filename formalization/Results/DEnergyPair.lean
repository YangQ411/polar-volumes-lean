import Results.DEnergyIBP
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore Transverse Input
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 260000
variable {K s : Set Plane} (U : Barrier K) (T : Plane ≃ₗ[ℝ] Plane)
    (q₀ : Plane) (S : Plane → Mat₂) (hs : IsOpen s) (hK : s ∩ sector T q₀ ⊆ K)
    (hK' : K ∩ s ⊆ sector T q₀)
    (hN : ∀ q ∈ s ∩ sector T q₀, q ∈ interior K →
      dualMatrix U.g q = (linearPart T)ᵀ *
        ((Matrix.diagonal (corner T q₀ q))⁻¹ + S (corner T q₀ q)) * linearPart T)
    (hk : IsCompact K) (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ q ∈ interior K, ∀ α, ‖W q α‖^2 = cotNorm (fderiv ℝ U.g q) α)

variable {a : ℝ} (ha : 0 < a)
  (hel : ∀ z ∈ domain T q₀ s, ∀ v : Idx → ℝ,
    a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (inverseBlock S z *ᵥ v))
  (hc : SmoothCoeff (domain T q₀ s) (inverseBlock S))

include hs hK hK' hN hf ha hel hc in
theorem graph_pair_jet (x : space hk W hw) {F : Z → ℝ}
    (hf₂ : ContDiffOn ℝ 2 F (domain T q₀ s))
    (hmass : ⇑(pull T q₀ hs hK (J hk W hw x)) =ᵐ[volume.restrict (domain T q₀ s)] F)
    (θ : tests) (ht' : tsupport θ.val ⊆ s)
    (hθ : Test (domain T q₀ s) (θ.val ∘ liftPoint T q₀)) :
    (∫ z in domain T q₀ s, θ.val (liftPoint T q₀ z) * divergence (inverseBlock S) F z) =
      -(areaFactor T * ⟪x.val.snd,derivL W hk hw θ⟫) := by
  obtain ⟨f,hf',ht⟩ := mem_closure_iff_seq_limit.mp (dense (A hk) (derivL W hk hw) x)
  choose u hu using hf'
  have h : Tendsto (fun n => test (A hk) (derivL W hk hw) (u n)) atTop (𝓝 x) :=
    ht.congr' (Eventually.of_forall fun n => (hu n).symm)
  have he := energy_bridge U T q₀ S hs hK hN W hf
  choose d g hg using grad_limit T q₀ hs hK hk W hw S (dualMatrix U.g) he ha hel u x h
  have hm : Tendsto (fun n => pull T q₀ hs hK (A hk (u n))) atTop
      (𝓝 (pull T q₀ hs hK (J hk W hw x))) :=
    ((pull T q₀ hs hK).continuous.tendsto _).comp (((J hk W hw).continuous.tendsto _).comp h)
  have hs' (n : ℕ) : ContDiff ℝ ∞ ((u n).val ∘ liftPoint T q₀) :=
    (tests_smooth (u n)).comp (lift_smooth T q₀)
  have hm' := fun n => pull_test T q₀ hs hK hk (u n)
  have hgd (i) := (hg i).2
  have hgr (i) := (hg i).1
  have hfst := weak_first (domain_open T q₀ hs) hs' hm hm' hgd hgr
  change (∫ z in domain T q₀ s, (θ.val ∘ liftPoint T q₀) z * divergence (inverseBlock S) F z) = _
  rw [weak_jet_divergence hc (domain_open T q₀ hs) hf₂ hθ hmass hfst]
  apply congrArg Neg.neg
  symm
  have htend : Tendsto (fun n => areaFactor T * ⟪derivL W hk hw (u n),derivL W hk hw θ⟫)
      atTop (𝓝 (areaFactor T * ⟪x.val.snd,derivL W hk hw θ⟫)) :=
    tendsto_const_nhds.mul ((derivative_limit hk W hw u x h).inner tendsto_const_nhds)
  refine tendsto_nhds_unique htend ?_
  apply (pair_limit S (domain_open T q₀ hs) hc hθ hs' hgd hgr).congr'
  exact Eventually.of_forall fun n =>
    supported_pair U T q₀ S hs hK hK' hN hk W hw hf θ (u n) ht'


include hs hK hK' hN hf ha hel hc in
theorem graph_pair_load (hk' : IsCompact (closure (domain T q₀ s)))
    (x : space hk W hw) {F : Plane → ℝ}
    (hf₂ : ContDiffOn ℝ 2 (F ∘ liftPoint T q₀) (domain T q₀ s))
    (hmass : ⇑(J hk W hw x) =ᵐ[volume.restrict K] F)
    (G : Model.L K ℝ) {f : Plane → ℝ} (hG : ⇑G =ᵐ[volume.restrict K] f)
    (hdiv : ∀ z ∈ domain T q₀ s, f (liftPoint T q₀ z) =
      divergence (inverseBlock S) (F ∘ liftPoint T q₀) z)
    (θ : tests) (ht : tsupport θ.val ⊆ s) :
    ⟪G,A hk θ⟫ = -⟪x.val.snd,derivL W hk hw θ⟫ := by
  have h₁ := (pull_value T q₀ hs hK (J hk W hw x)).trans
    (pull_ae T q₀ hs hK (P:=fun q => J hk W hw x q = F q) hmass)
  have h₂ := (pull_value T q₀ hs hK G).trans
    (pull_ae T q₀ hs hK (P:=fun q => G q = f q) hG)
  apply mul_left_cancel₀ (areaFactor_pos T).ne'
  rw [← supported_mass T q₀ hs hK hK' hk G θ ht,mul_neg]
  refine Eq.trans ?_ (graph_pair_jet U T q₀ S hs hK hK' hN hk W hw hf ha hel hc x hf₂ h₁ θ ht
    (Rotation.lift_test hk' ht))
  apply integral_congr_ae
  filter_upwards [h₂,ae_restrict_mem (domain_open T q₀ hs).measurableSet] with z he hsz
  exact congrArg (θ.val (liftPoint T q₀ z) * ·) (he.trans (hdiv z hsz))

#print axioms graph_pair_jet
#print axioms graph_pair_load
end PolarVolumes.LocalLift.Sobolev
