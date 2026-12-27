import Results.CMoveEnergy
import Results.CSpaceSeven
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Matrix RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 7000
variable {V : Set Z} {χ : Z → ℝ}

variable {C : Z → Block} {M a s : ℝ}

def Approximable (u : Ambient V) : Prop :=
  ∃ f, ApproxJet V f (⇑(u none)) (fun i => ⇑(u (some i)))

theorem canon {u : Ambient V} {f : ℕ → Z → ℝ} {v : Z → ℝ} {g : Idx → Z → ℝ}
    (ha : ApproxJet V f v g)
    (hm : ⇑(u none) =ᵐ[volume.restrict V] v)
    (hd : ∀ i, ⇑(u (some i)) =ᵐ[volume.restrict V] g i) : Approximable u := by
  refine ⟨f,ha.smooth,Lp.stronglyMeasurable _,fun _ => Lp.stronglyMeasurable _,?_,?_⟩
  · obtain ⟨m,x,he,hx,ht⟩ := ha.mass
    exact ⟨m,x,he,hx.trans hm.symm,ht⟩
  intro i
  obtain ⟨m,x,he,hx,ht⟩ := ha.grad i
  exact ⟨m,x,he,hx.trans (hd i).symm,ht⟩

theorem identified (ho : IsOpen V) (hb : ∀ x ∈ V, |first x| ≤ 1)
    (hc : SmoothCoeff V C) (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M)
    (hel : ∀ z ∈ V, ∀ v : Idx → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (hs : 4*|s| < a) (ht : Test V χ) :
    ∃ K : Z → Change V, ContDiffAt ℝ 6 K 0 ∧
      (∀ n : ℕ, n ≤ 6 → ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Ambient V,
        ‖iteratedFDeriv ℝ n (fun h => K h u) 0‖ ≤ B * ‖u‖) ∧
      ∀ᶠ h in 𝓝 (0:Z), ∀ u : Ambient V, Approximable u → WeakEnergy C s u →
        (⇑((K h u).val none) =ᵐ[volume.restrict V] fun z => u none (move χ h z) - u none z) ∧
        (∀ i, ⇑((K h u).val (some i)) =ᵐ[volume.restrict V] fun z =>
          movedGrad χ h (fun j => ⇑(u (some j))) i z - u (some i) z) ∧
        ∀ y : zeroSpace V, value C s (u+(K h u).val) y.val +
          delta (actual C s χ h) (u+(K h u).val) y.val = 0 := by
  obtain ⟨h0,hA,_⟩ := actual_family ht hc s
  obtain ⟨K,hK,hk,hn,_⟩ := shifted_variation ho hb hc hM hel hs h0 hA
  refine ⟨K,hK,hn,?_⟩
  filter_upwards [hk,translated_limit_core ho ht,transformed ho hc hM ht s] with h hq hx he
  rintro u ⟨f,hf⟩ hw
  obtain ⟨v,hv,hd⟩ := hx hf
  have hp : Pulled χ h u (u+v.val) := by
    constructor
    · filter_upwards [hv,Lp.coeFn_add (u none) (v.val none)] with z hz hz'
      change (u none + v.val none) z = _
      rw [hz',Pi.add_apply,hz]; abel
    have h1 (i : Idx) : ∀ᵐ z ∂volume.restrict V, gradSlot (u+v.val) z i =
        movedGrad χ h (fun j => ⇑(u (some j))) i z := by
      filter_upwards [hd i,Lp.coeFn_add (u (some i)) (v.val (some i))] with z hz hz'
      change (u (some i) + v.val (some i)) z = _
      rw [hz',Pi.add_apply,hz]; abel
    filter_upwards [ae_all_iff.mpr h1] with z hz
    exact funext hz
  have hvar := he u _ hw hp
  have hE := (hq u v).mpr hvar
  rw [← hE]
  exact ⟨hv,hd,hvar⟩

theorem identified_spatial (ho : IsOpen V) (hb : ∀ x ∈ V, |first x| ≤ 1)
    (hc : SmoothCoeff V C) (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M)
    (hel : ∀ z ∈ V, ∀ v : Idx → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (hs : 4*|s| < a) (ht : Test V χ) {W : Set Z} (hw : W ⊆ V)
    (h1 : ∀ z ∈ W, χ z = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Ambient V, Approximable u → WeakEnergy C s u →
      ∀ l : List Idx, l.length ≤ 7 → ∃ v : Scalar V,
        Spatial W (u none) l v ∧ ‖v‖ ≤ B * ‖u‖ := by
  obtain ⟨K,hK,_,he⟩ := identified ho hb hc hM hel hs ht
  obtain ⟨B,hB,h⟩ := spatial_seven ho hw ht h1 hK
  exact ⟨B,hB,fun u hu hw => h u (he.mono (fun _ hh => (hh u hu hw).1))⟩

#print axioms identified
#print axioms identified_spatial

end PolarVolumes.LocalLift.Sobolev.Dirichlet
