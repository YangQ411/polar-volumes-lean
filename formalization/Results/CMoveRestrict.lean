import Results.CMoveIdentify
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Matrix RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 7000
variable {V : Set Z} {χ : Z → ℝ}

variable {W : Set Z} {C : Z → Block} {M s : ℝ}

def restrictScalar (hi : W ⊆ V) : Scalar V →L[ℝ] Scalar W :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
    (by rw [one_smul]; exact Measure.restrict_mono hi le_rfl)

lemma restrictScalar_ae (hi : W ⊆ V) (u : Scalar V) :
    ⇑(restrictScalar hi u) =ᵐ[volume.restrict W] ⇑u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ _

lemma restrictScalar_le (hi : W ⊆ V) (u : Scalar V) : ‖restrictScalar hi u‖ ≤ ‖u‖ := by
  have h : ‖restrictScalar hi‖ ≤ 1 := by
    have ht : volume.restrict W ≤ (1 : ENNReal) • volume.restrict V := by
      rw [one_smul]
      exact Measure.restrict_mono hi le_rfl
    simpa [restrictScalar] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E:=ℝ) (p:=2) ENNReal.one_ne_top ht)
  simpa using (restrictScalar hi).le_of_opNorm_le h u

def smaller (hi : W ⊆ V) (u : Ambient V) : Ambient W :=
  WithLp.toLp 2 (fun i => restrictScalar hi (u i))

theorem smaller_ae (hi : W ⊆ V) (u : Ambient V) (i : Option Idx) :
    ⇑(smaller hi u i) =ᵐ[volume.restrict W] ⇑(u i) :=
  restrictScalar_ae hi _

lemma RepLimit.shrink (hi : W ⊆ V) {u f} (h : RepLimit V u f) : RepLimit W u f := by
  obtain ⟨m,x,hm,hx,ht⟩ := h
  have hs : volume.restrict W ≤ volume.restrict V := Measure.restrict_mono hi le_rfl
  exact ⟨fun n => restrictScalar hi (m n),restrictScalar hi x,fun n =>
    (restrictScalar_ae _ _).trans (ae_mono hs (hm n)),
    (restrictScalar_ae _ _).trans (ae_mono hs hx),
    (restrictScalar hi).continuous.continuousAt.tendsto.comp ht⟩

theorem Approximable.shrink (hi : W ⊆ V) {u : Ambient V} (hu : Approximable u) :
    Approximable (smaller hi u) := by
  obtain ⟨f,hf⟩ := hu
  exact canon (f:=f) (v:=⇑(u none)) (g:=fun i => ⇑(u (some i)))
    ⟨hf.smooth,hf.meas,hf.gradMeas,hf.mass.shrink hi,fun i => (hf.grad i).shrink hi⟩
    (smaller_ae hi u none) (fun i => smaller_ae hi u (some i))

theorem WeakEnergy.shrink (ho : IsOpen V) (hw : IsOpen W) (hi : W ⊆ V)
    (hc : SmoothCoeff V C) (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M)
    {u : Ambient V} (hu : WeakEnergy C s u) : WeakEnergy C s (smaller hi u) := by
  have hc' : SmoothCoeff W C := fun z hz => hc z (hi hz)
  have hm' : ∀ z ∈ W, ∀ i j, |C z i j| ≤ M := fun z hz => hM z (hi hz)
  obtain ⟨b,hb⟩ := bounded_form hw C s hc' hm'
  have he : b (smaller hi u) = 0 := by
    apply on_core (b:=b) (u:=smaller hi u)
    rintro y ⟨θ,hθ,hv,hd⟩
    have hθ' : Test V θ := ⟨hθ.smooth,hθ.compact,hθ.inside.trans hi⟩
    have hg := weak_test ho hc hM hu hθ'
    have hz : ∀ z ∈ V \ W,
        realGrad θ z ⬝ᵥ C z *ᵥ gradSlot u z - s * (θ z * u none z) = 0 := by
      intro z hz
      have h0 : realGrad θ z = 0 := funext fun i => (hθ.partial i).zero z hz.2
      simp [h0,hθ.zero z hz.2]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ho.measurableSet hi hz] at hg
    rw [hb,(int_energy hw hc' hm' s _ _).2]
    refine (integral_congr_ae ?_).trans hg
    have ha : ∀ᵐ z ∂volume.restrict W, gradSlot (smaller hi u) z = gradSlot u z := by
      filter_upwards [ae_all_iff.mpr (fun i => smaller_ae hi u (some i))] with z he
      exact funext he
    have hf : ∀ᵐ z ∂volume.restrict W, gradSlot y.val z = realGrad θ z := by
      filter_upwards [ae_all_iff.mpr hd] with z he
      exact funext he
    filter_upwards [ha,hf,hv,smaller_ae hi u none] with z h1 h2 h3 h4
    simp only [energy,h1,h2,h3,h4]
  intro y
  rw [← hb,he]
  rfl

#print axioms WeakEnergy.shrink
#print axioms Approximable.shrink

end PolarVolumes.LocalLift.Sobolev.Dirichlet
