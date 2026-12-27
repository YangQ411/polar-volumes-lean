import Results.LiftedField
noncomputable section
namespace PolarVolumes.Lifted
open Set Filter
open scoped Topology
variable {K Q E ι : Type} [TopologicalSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : K → K → ℝ} {p : K → Q}

abbrev Grad (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Hess (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] Grad E
abbrev Triple (w : K → K → ℝ) (p : K → Q) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ↥(compatible w p) × Field w (Grad E) × Field w (Hess E)

def correct (U : Set E) (q : E → K) (v : Triple w p E) : Prop :=
  ∀ x ∈ U, HasFDerivAt (fun z => v.1.val.val.1 (q z)) (v.2.1.val.1 (q x)) x ∧
    HasFDerivAt (fun z => v.2.1.val.1 (q z)) (v.2.2.val.1 (q x)) x

def jets (w : K → K → ℝ) (p : K → Q) (U : ι → Set E) (q : ι → E → K) :
    Submodule ℝ (Triple w p E) where
  carrier := {v | ∀ i, correct (U i) (q i) v}
  zero_mem' := by
    intro i x _
    exact ⟨hasFDerivAt_const (0 : ℝ) x (𝕜 := ℝ), hasFDerivAt_const (0 : Grad E) x (𝕜 := ℝ)⟩
  add_mem' := by
    intro u v hu hv i x hx
    exact ⟨(hu i x hx).1.add (hv i x hx).1,(hu i x hx).2.add (hv i x hx).2⟩
  smul_mem' := by
    intro c u hu i x hx
    exact ⟨(hu i x hx).1.const_smul c,(hu i x hx).2.const_smul c⟩

theorem jets_closed (w : K → K → ℝ) (p : K → Q) (U : ι → Set E) (q : ι → E → K)
    (ho : ∀ i, IsOpen (U i)) : IsClosed (jets w p U q : Set (Triple w p E)) := by
  refine IsSeqClosed.isClosed ?_
  intro v u hv ht
  have h0 : Tendsto (fun n => (v n).1.val) atTop (𝓝 u.1.val) :=
    (continuous_subtype_val.tendsto _).comp ht.fst_nhds
  intro i x hx
  have hu := uniform_values ht.snd_nhds.fst_nhds (U i) (q i)
  exact ⟨hasFDerivAt_of_tendstoUniformlyOn (ho i) hu (fun n y hy => (hv n i y hy).1)
    (fun y hy => (uniform_values h0 (U i) (q i)).tendsto_at hy) hx,
    hasFDerivAt_of_tendstoUniformlyOn (ho i) (uniform_values ht.snd_nhds.snd_nhds (U i) (q i))
      (fun n y hy => (hv n i y hy).2) (fun y hy => hu.tendsto_at hy) hx⟩

theorem jets_complete (w : K → K → ℝ) (p : K → Q) (U : ι → Set E) (q : ι → E → K)
    (ho : ∀ i, IsOpen (U i)) : CompleteSpace (jets w p U q) :=
  (jets_closed w p U q ho).completeSpace_coe

#print axioms jets_closed
#print axioms jets_complete
end PolarVolumes.Lifted
