import Results.StrictRows
import Results.FacetFan

open PolarVolumes.Fields PolarVolumes.Area Set MvPolynomial Filter Topology
namespace PolarVolumes.Incidence
noncomputable section
variable {ι : Type} [Fintype ι] (σ : Equiv.Perm ι)

def recover (r : ι → ℝ × ℝ) := chart (shift r (-center σ r)) (-center σ r)
def region := {r : ι → ℝ × ℝ | openChart σ r ∧ recover σ r ∈ strictRows σ ∧
    ∀ i, 0 < gap (recover σ r) i (center σ r)}

lemma region_open : IsOpen (region σ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro r ⟨hr,hs,hg⟩
  have hm : Continuous (fun z : ι → ℝ × ℝ => mass σ z) := by
    unfold mass twiceArea det
    fun_prop
  have hc : ContinuousAt (fun z : ι → ℝ × ℝ => center σ z) r := by
    have hi := hm.continuousAt.inv₀ (isUnit_iff_ne_zero.mp hr.1)
    simp only [center,Ring.inverse_eq_inv]
    apply ContinuousAt.prodMk <;> apply hi.mul <;> unfold moment det <;> fun_prop
  have hd (i : ι) : ContinuousAt (fun z : ι → ℝ × ℝ =>
      1 + paired (z i - center σ z) (center σ z)) r := by
    have hn := (continuous_apply i).continuousAt.sub hc
    exact continuousAt_const.add ((hn.fst.mul hc.fst).add (hn.snd.mul hc.snd))
  have ha : ContinuousAt (recover σ) r := by
    apply continuousAt_pi.mpr
    intro i
    have hi : ContinuousAt (fun z : ι → ℝ × ℝ =>
        (1 - paired (shift z (-center σ z) i) (-center σ z))⁻¹) r := by
      have e : (fun z : ι → ℝ × ℝ => (1 - paired (shift z (-center σ z) i) (-center σ z))⁻¹) =
          fun z => (1 + paired (z i - center σ z) (center σ z))⁻¹ := by
        funext z
        congr 1
        simp [paired,shift]
        ring
      rw [e]
      exact (hd i).inv₀ (isUnit_iff_ne_zero.mp (hr.2 i))
    simp only [recover,chart,scale,Ring.inverse_eq_inv]
    have hn := (continuous_apply i).continuousAt.add hc.neg
    exact (hi.mul hn.fst).prodMk (hi.mul hn.snd)
  have hh (i : ι) : ContinuousAt (fun z => gap (recover σ z) i (center σ z)) r := by
    have h := continuousAt_pi.mp ha i
    exact continuousAt_const.sub ((h.fst.mul hc.fst).add (h.snd.mul hc.snd))
  have op : ∀ᶠ z in 𝓝 r, openChart σ z := by
    have he := hm.continuousAt.eventually_ne (isUnit_iff_ne_zero.mp hr.1)
    have hd' := eventually_all.mpr fun i => (hd i).eventually_ne (isUnit_iff_ne_zero.mp (hr.2 i))
    filter_upwards [he,hd'] with z hz hz'
    exact ⟨isUnit_iff_ne_zero.mpr hz,fun i => isUnit_iff_ne_zero.mpr (hz' i)⟩
  have he := eventually_all.mpr fun i => (hh i).eventually (lt_mem_nhds (hg i))
  filter_upwards [op,ha.eventually ((strict_open σ).eventually_mem hs),he] with z hz hz' h
  exact ⟨hz,hz',h⟩

lemma cycle_all (n : ℕ) (i : Fin (n+3)) :
    finRotate _ i ≠ i ∧ finRotate _ (finRotate _ i) ≠ i := by
  obtain ⟨i,hi⟩ := i
  by_cases h : i < n+2
  · rw [finRotate_of_lt h]
    by_cases k : i+1 < n+2
    · rw [finRotate_of_lt k]
      constructor <;> intro e <;> have he := congrArg Fin.val e <;> simp at he; omega
    · have e : i = n+1 := by omega
      subst i
      rw [finRotate_last']
      constructor <;> intro e <;> have he := congrArg Fin.val e <;> simp at he
  · have e : i = n+2 := by omega
    subst i
    rw [finRotate_last',finRotate_of_lt (show 0 < n+2 by omega)]
    constructor <;> intro e <;> have he := congrArg Fin.val e <;> simp at he

variable [Nonempty ι]
theorem region_nonempty (n : ℕ) : (region (finRotate (n+3))).Nonempty := by
  let σ := finRotate (n+3)
  have hd := strict_nonempty n
  obtain ⟨F,he,ho,hf⟩ := fan_of_facets σ (exampleRows n)
    (fun i => (cycle_all n i).1) (fun i => (cycle_all n i).2) hd.1 hd.2
  obtain ⟨z,⟨hz,hm⟩,_⟩ := F.uniqueMinimum ⟨0,ho⟩
  have ⟨hg,_,hst⟩ := (incidenceModel F 0 ho).2.1 z hz
  have hc := hst.mp hm
  rw [he,hf] at hc
  rw [hf] at hg
  let p := (⟨(exampleRows n,xy (z-0)),hc⟩ :
    {z : (Fin (n+3) → ℝ × ℝ) × ℝ × ℝ // critical σ z.1 z.2})
  let r := incidenceEquiv σ p
  have e : (recover σ r.val,center σ r.val) = p.val :=
    congrArg Subtype.val ((incidenceEquiv σ).symm_apply_apply p)
  refine ⟨r.val,r.property,?_⟩
  change recover σ r.val ∈ strictRows σ ∧ ∀ i, 0 < gap (recover σ r.val) i (center σ r.val)
  rw [show recover σ r.val = exampleRows n from congrArg Prod.fst e,
    show center σ r.val = xy (z-0) from congrArg Prod.snd e]
  exact ⟨hd,hg⟩

def realMinimum (r : ι → ℝ × ℝ) : Prop :=
  ∃ (F : Fan ι) (z : Plane), cyclic F = σ ∧ (0 : Plane) ∈ interior F.body ∧
    z ∈ interior F.body ∧ IsMinOn F.polarArea (interior F.body) z ∧
    r = shift (chart (facets F 0) (xy z)) (xy z)

lemma minimum_of_region (h₁ : ∀ i, σ i ≠ i) (h₂ : ∀ i, σ (σ i) ≠ i)
    (r : ι → ℝ × ℝ) (hr : r ∈ region σ) : realMinimum σ r := by
  obtain ⟨F,he,ho,hf⟩ := fan_of_facets σ (recover σ r) h₁ h₂ hr.2.1.1 hr.2.1.2
  let z : Plane := ![(center σ r).1,(center σ r).2]
  have ez : xy z = center σ r := rfl
  have hz : z ∈ interior F.body := by
    apply (F.interior_iff z).mpr
    intro i
    have e := normalizedGap F 0 z ho i
    rw [sub_zero,ez,hf] at e
    exact (div_pos_iff_of_pos_right ((F.interior_iff 0).mp ho i)).mp
      (e ▸ hr.2.2 i : 0 < F.slack i z / F.slack i 0)
  have hb := backwardsChart σ _ _ (backward σ r hr.1)
  refine ⟨F,z,he,ho,hz,?_,?_⟩
  · apply (normalizedStationarity F 0 z ho hz).mpr
    rw [he,hf,sub_zero,ez]
    exact hb.1
  · rw [hf,ez,recover,hb.2]
    funext i
    simp [shift]

/-- Vanishing on genuine real minimizers forces vanishing on the entire
incidence, with arbitrary real coefficients, including localized functions. -/
theorem minimizer_density (n : ℕ) (f : Coord (finRotate (n+3)) ℝ)
    (hf : ∀ (r : Fin (n+3) → ℝ × ℝ) (h : openChart (finRotate _) r),
      realMinimum (finRotate _) r → evLift (finRotate _) ℝ r h f = 0) : f = 0 := by
  let σ := finRotate (n+3)
  let M := Submonoid.powers (polynomial σ ℝ)
  obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj M f
  change f * algebraMap _ (Coord σ ℝ) s.val = algebraMap _ (Coord σ ℝ) p at hs
  have van (r : Fin (n+3) → ℝ × ℝ) (hr : r ∈ region σ) : tupleEval ℝ r p = 0 := by
    have hmin := minimum_of_region σ (fun i => (cycle_all n i).1)
      (fun i => (cycle_all n i).2) r hr
    rw [← evLift_eq σ r hr.1 p,← hs,map_mul,hf r hr.1 hmin,zero_mul]
  have hp : p = 0 := by
    obtain ⟨r,hr⟩ := region_nonempty n
    let v : Fin (n+3) × Bool → ℝ := fun j => if j.2 then (r j.1).2 else (r j.1).1
    have hv : unpack v = r := by funext i; rfl
    have ho : IsOpen (unpack ⁻¹' region σ) := (region_open σ).preimage
      (show Continuous (unpack (ι := Fin (n+3))) by unfold unpack; fun_prop)
    have hn := ho.mem_nhds (show v ∈ unpack ⁻¹' region σ by rw [mem_preimage,hv]; exact hr)
    rw [nhds_pi, Filter.mem_pi] at hn
    obtain ⟨I,_,t,ht,hsub⟩ := hn
    apply MvPolynomial.funext_set t (fun i => infinite_of_mem_nhds _ (ht i))
    intro u hu
    have h := van (unpack u) (hsub fun i _ => hu i (mem_univ _))
    have he : (fun j : Fin (n+3) × Bool =>
        if j.2 then (unpack u j.1).2 else (unpack u j.1).1) = u := by
      funext ⟨i,b⟩
      cases b <;> rfl
    unfold tupleEval at h
    rw [he] at h
    simpa using h
  rw [hp,map_zero] at hs
  exact (IsLocalization.map_units (Coord σ ℝ) s).mul_right_cancel (by rw [zero_mul]; exact hs)

theorem incidenceDominanceAndDensity (n : ℕ) :
    Function.Injective (projection (finRotate (n+3))) ∧
    (∀ f : Coord (finRotate (n+3)) ℝ,
      (∀ (r : Fin (n+3) → ℝ × ℝ) (h : openChart (finRotate _) r),
       realMinimum (finRotate _) r → evLift (finRotate _) ℝ r h f = 0) → f = 0) :=
  ⟨incidenceDominance n,minimizer_density n⟩

end
end PolarVolumes.Incidence
