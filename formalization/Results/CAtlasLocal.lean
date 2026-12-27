import Results.CAtlasWeak
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 14000
set_option synthInstance.maxHeartbeats 280000

variable {D : Set Z} {a : Z → Block} {S : M} {ρ : ℝ} {x₀ : E} {α r : ℝ}

theorem local_weak_upgrade {w : Z} {U : Set E} (ha : 0 < α) (hl : α < 1)
    (hD : IsOpen D) (hc : SmoothCoeff D a) (hw : w ∈ D)
    (hp : (transfer a (fourEquiv w)).PosDef) (hu : U ∈ 𝓝 (fourEquiv w)) (r : ℝ) :
    ∃ W : Set Z, IsOpen W ∧ w ∈ W ∧ W ⊆ D ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ (source : E → ℝ) (d N : ℝ), 0 ≤ N → Bound U α N source →
      ∀ {x G : Scalar D} {u : ℕ → Z → ℝ} {g : Idx → Scalar D}, WeakDiv a g G →
      ApproxJet D u (⇑x) (fun i => ⇑(g i)) →
      (∀ᵐ z ∂volume.restrict D, G z + r * x z = source (fourEquiv z) + d) →
      ∃ f : Z → ℝ, Jet W α (B*(‖x‖+N+|d|)) f ∧ f =ᵐ[volume.restrict W] ⇑x := by
  have h := transfer_smooth hc hw
  have hd : fourEquiv.symm ⁻¹' D ∈ 𝓝 (fourEquiv w) :=
    (hD.preimage fourEquiv.symm.continuous).mem_nhds (by simpa using hw)
  obtain ⟨S,C,hs,_,_,he,hC,hsmall⟩ := normalized h hp (inter_mem hu hd) ha hl r
  obtain ⟨ρ,⟨ht,_,hsolve⟩,⟨hr,hm,hel⟩,hρ⟩ :=
    (hsmall.and ((scaled_bounds h he r).and self_mem_nhdsWithin)).exists
  change 0 < ρ at hρ
  have hi := Dmaps (x₀:=fourEquiv w) (S:=S) (ρ:=ρ) (D:=D) (fun x hx => (ht x hx).2)
  obtain ⟨B,hb,hb'⟩ := weak_jet ha hl hD hc hs hρ hi hr hm hel
  let W := F (fourEquiv w) S ρ '' Dball 5
  have ho : IsOpen W := original_open hs hρ (Dopen 5) _
  have hmem : w ∈ W := ⟨0,by norm_num [Dball],by simp [F,T,chart]⟩
  refine ⟨W,ho,hmem,(hi.mono_left ((Dsub (show 5 < 8 by decide)).trans subset_closure)).image_subset,B*(1+ρ^2*C),by positivity,?_⟩
  intro source d N hn hsou x G u g hg happ hG
  obtain ⟨v,hv,heq⟩ := hsolve source d N hn
    ⟨fun y hy => hsou.1 _ hy.1,fun y hy z hz => hsou.2 _ hy.1 _ hz.1⟩
  obtain ⟨f,hf,hfm⟩ := hb' (by positivity) hg happ hG hv heq
  refine ⟨f,hf.local_eq Subset.rfl ho (fun _ _ => rfl) ?_,hfm⟩
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hb
  have t := product_estimate zero_le_one (show 0 ≤ ρ^2*C by positivity) (norm_nonneg x)
    (add_nonneg hn (abs_nonneg d))
  linarith only [t]

#print axioms local_weak_upgrade
end PolarVolumes.Schauder.Newton.Affine
