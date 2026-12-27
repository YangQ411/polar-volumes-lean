import Results.FCompactPoisson
noncomputable section
namespace PolarVolumes.LocalLift.PathCompact
open Set Filter MeasureTheory Metric Schauder Sobolev Sobolev.Dirichlet
open scoped Topology ContDiff Matrix MatrixOrder 
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 360000

open Schauder.Newton.Affine
variable {V : Set Z} {v : Z → ℝ} {B α : ℝ}

lemma trace_source (hb : 0 ≤ B) (ha : 0 < α) (hl : α < 1)
    (h : BoundedLip V B (fullTrace v)) :
    let N := B * (1 + ‖fourEquiv.symm.toContinuousLinearMap‖)
    Bound (fourEquiv.symm ⁻¹' V) α (gapFactor α 1 * N) (fullTrace v ∘ fourEquiv.symm) := by
  intro N
  let L := fourEquiv.symm.toContinuousLinearMap
  have hp : B ≤ N := le_mul_of_one_le_right hb (le_add_of_nonneg_right (norm_nonneg _))
  have hm : 0 ≤ N := hb.trans hp
  have hc : Control (fourEquiv.symm ⁻¹' V) α (gapFactor α 1 * N) (fullTrace v ∘ fourEquiv.symm) := by
    apply pair_bound ha hm zero_lt_one
    · exact fun x hx => (h.1 _ hx).trans hp
    intro x hx y hy hd
    refine (h.2 _ hx _ hy).trans ?_
    have hd' : dist (fourEquiv.symm x) (fourEquiv.symm y) ≤ ‖L‖ * dist x y := by
      rw [dist_eq_norm,dist_eq_norm,← map_sub]
      exact L.le_opNorm _
    refine (mul_le_mul_of_nonneg_left hd' hb).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hb)
      (Real.self_le_rpow_of_le_one dist_nonneg hd.le hl.le) dist_nonneg hm
  simpa only [Control,Bound,Real.norm_eq_abs] using hc

theorem uniform_jet {w : Z} (ho : IsOpen V) (hk : IsCompact (closure V))
    (hw : w ∈ V) (hb : 0 ≤ B) (ha : 0 < α) (hl : α < 1) :
    ∃ W : Set Z, IsOpen W ∧ w ∈ W ∧ W ⊆ V ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ f : Z → ℝ, (∀ z ∈ closure V, ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y) →
        (∀ z ∈ V, ‖f z‖ ≤ B) → BoundedLip V B (fullTrace f) →
        Jet W α M f := by
  let a := fun _ : Z => (1:Block)
  have hs : SmoothCoeff V a := fun _ _ _ _ => contDiffAt_const
  have hp : (a w).PosDef := Matrix.PosDef.one
  have hn : fourEquiv.symm ⁻¹' V ∈ 𝓝 (fourEquiv w) :=
    (ho.preimage fourEquiv.symm.continuous).mem_nhds (by simpa using hw)
  obtain ⟨W,hW,hw',hi,C,hC,h⟩ := local_weak_upgrade ha hl ho hs hw
    (transfer_pos (B:=a) (z:=w) hp) hn 0
  let N := gapFactor α 1 * (B * (1 + ‖fourEquiv.symm.toContinuousLinearMap‖))
  have hN : 0 ≤ N := mul_nonneg (zero_le_one.trans (gap_ge zero_lt_one α)) (by positivity)
  let M := C * (Real.sqrt (volume.real V * B^2) + N + |(0:ℝ)|)
  refine ⟨W,hW,hw',hi,M,by unfold M; positivity,?_⟩
  intro f hf hB ht
  obtain ⟨v,hv,he⟩ := Seeley.patch isClosed_closure (f:=f) (K:=closure V) (by
    intro z hz
    exact ⟨f,(hf z hz).self_of_nhds,EventuallyEq.rfl,hf z hz⟩)
  have hv' : ContDiff ℝ 2 v := hv.of_le (by simp)
  have hev (z) (hz : z ∈ V) : fullTrace v z = fullTrace f z := by
    have h' : v =ᶠ[𝓝 z] f := by
      filter_upwards [ho.mem_nhds hz] with y hy using he (subset_closure hy)
    rw [fullTrace,fullTrace,(h'.fderiv (𝕜:=ℝ)).fderiv_eq]
  obtain ⟨x,G,u,g,hx,hG,hd,hu,hm⟩ := trace_weak ho hk hv'
    (fun z hz => by rw [he (subset_closure hz)]; exact hB z hz)
    (fun z hz => by rw [hev z hz]; exact ht.1 z hz)
  have heq : ∀ᵐ z ∂volume.restrict V,
      G z + 0 * x z = (fullTrace f ∘ fourEquiv.symm) (fourEquiv z) + 0 := by
    filter_upwards [ae_restrict_mem ho.measurableSet,hG] with z hz hgz
    simp [hgz,hev _ hz]
  obtain ⟨b,hj,hb'⟩ := h _ 0 N hN (trace_source hb ha hl ht) hd hu heq
  have heb : EqOn b v W := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ hW
      (fun z hz => ((hj.1 _ hz).1.continuousAt).continuousWithinAt) hv.continuous.continuousOn
    exact hb'.trans (ae_mono (Measure.restrict_mono hi le_rfl) hx)
  apply hj.local_eq Subset.rfl hW (fun z hz => (he (subset_closure (hi hz))).symm.trans (heb hz).symm)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm le_rfl) le_rfl) hC

#print axioms uniform_jet
end PolarVolumes.LocalLift.PathCompact
