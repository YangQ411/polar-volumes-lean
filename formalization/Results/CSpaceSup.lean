import Results.CSpaceApprox
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution RealInnerProductSpace
set_option synthInstance.maxSize 7000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 260000
variable {V W : Set Z} {χ φ : Z → ℝ}

variable {O : Set Z}

/-- The same geometric constant controls the actual weak derivative
representatives, including all third derivatives, almost everywhere. -/
theorem spatial_sup (ho : IsOpen V) (hv : volume V ≠ ⊤) (hw : W ⊆ V)
    (hop : IsOpen W) (hk : IsCompact (closure O)) (hi : closure O ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ) (u : Scalar V), Seven W B u →
      ∀ (l : List Idx), l.length ≤ 3 → ∀ v : Scalar V, Spatial W u l v →
        ∀ᵐ x ∂volume.restrict O, ‖v x‖ ≤ C * B := by
  obtain ⟨C,hC,h⟩ := approx_derivatives ho hv hw hop hk hi
  refine ⟨C,hC,?_⟩
  intro B u hu l hl v hsp
  obtain ⟨f,hf,hb,_,ht⟩ := h B u hu
  have hcl : ∀ᵐ x ∂volume.restrict O, x ∈ closure O :=
    ae_mono (Measure.restrict_mono subset_closure le_rfl)
      (ae_restrict_mem isClosed_closure.measurableSet)
  filter_upwards [ht l v hsp,hcl] with x hx hx'
  apply le_of_tendsto hx.norm
  filter_upwards with n
  have cont := mixed_smooth (hf n) l
  have hclosed : IsClosed {z | ‖mixed l (f n) z‖ ≤ C * B} :=
    isClosed_le cont.continuous.norm continuous_const
  exact closure_minimal (fun z hz => hb n l hl z hz) hclosed hx'

theorem seven_sup (ho : IsOpen V) (hv : volume V ≠ ⊤) (hw : W ⊆ V)
    (hop : IsOpen W) (hk : IsCompact (closure O)) (hi : closure O ⊆ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ) (u : Scalar V), Seven W B u →
      ∃ v : List Idx → Scalar V,
        (∀ l : List Idx, l.length ≤ 7 → Spatial W u l (v l) ∧ ‖v l‖ ≤ B) ∧
        ∀ᵐ x ∂volume.restrict O, ∀ l : List Idx, l.length ≤ 3 → ‖v l x‖ ≤ C * B := by
  obtain ⟨C,hC,h⟩ := spatial_sup ho hv hw hop hk hi
  refine ⟨C,hC,?_⟩
  intro B u hu
  have he (l : List Idx) : ∃ v : Scalar V, l.length ≤ 7 → Spatial W u l v ∧ ‖v‖ ≤ B := by
    by_cases hl : l.length ≤ 7
    · obtain ⟨v,hv⟩ := hu l hl
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun hn => (hl hn).elim⟩
  choose v hv' using he
  refine ⟨v,hv',ae_all_iff.mpr (fun l => ae_all_iff.mpr (fun hl => ?_))⟩
  exact h B u hu l hl (v l) (hv' l (by omega)).1

#print axioms spatial_sup
#print axioms seven_sup
end PolarVolumes.LocalLift.Sobolev.Dirichlet
