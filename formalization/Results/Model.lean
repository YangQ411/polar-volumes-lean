import Results.FanMinimum
import Results.RealBranch

/-! The normalized chart, the true one-sided polar measure, and the stationary
equations. No assumption of general position is used in the real argument. -/
noncomputable section
namespace PolarVolumes.Incidence
open PolarVolumes.Fields PolarVolumes.Area
variable {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι)

def xy (v : Plane) := (v 0,v 1)

omit [Nonempty ι] in
lemma bijectiveNext : Function.Bijective F.next := by
  have hs : Function.Surjective F.next := fun i => ⟨F.prev i,F.ends i⟩
  exact ⟨Finite.injective_iff_surjective.mpr hs,hs⟩

def cyclic := Equiv.ofBijective F.next (bijectiveNext F)

omit [Nonempty ι] in
lemma prevNext (i : ι) : F.prev (cyclic F i) = i :=
  (bijectiveNext F).1 (F.ends (cyclic F i))

def facets (o : Plane) := fun i => xy (F.normal i o)

lemma normalizedGap (o z : Plane) (ho : o ∈ interior F.body) (i : ι) :
    gap (facets F o) i (xy (z-o)) = F.slack i z / F.slack i o := by
  have h := (F.interior_iff _).mp ho i
  simp only [gap,facets,xy,Fan.normal,paired,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  field_simp
  unfold Fan.slack dot
  ring

lemma inside (o z : Plane) (ho : o ∈ interior F.body) :
    z ∈ F.body ↔ ∀ i, paired (facets F o i) (xy (z-o)) ≤ 1 := by
  rw [F.mem_body_iff]
  apply forall_congr'
  intro i
  have he := normalizedGap F o z ho i
  unfold gap at he
  conv_rhs => rw [← sub_nonneg,he]
  rw [le_div_iff₀ ((F.interior_iff _).mp ho i),zero_mul]

lemma normalizedChart (o z : Plane) (ho : o ∈ interior F.body) (hz : z ∈ interior F.body) :
    chart (facets F o) (xy (z-o)) = facets F z := by
  funext i
  have ha := (F.interior_iff _).mp ho i
  have hb := (F.interior_iff _).mp hz i
  have he := normalizedGap F o z ho i
  unfold gap at he
  unfold chart scale
  rw [he]
  simp only [facets,xy,Fan.normal,Pi.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  apply Prod.ext <;> dsimp only <;> field_simp

omit [Fintype ι] [Nonempty ι] in
lemma det_eq (x : Plane) (i : ι) :
    det (facets F x (F.prev i)) (facets F x i) = 2 * F.term x i := by
  change wedge (F.normal (F.prev i) x) (F.normal i x) = _
  rw [F.normal_det]
  unfold Fan.term Fan.num
  ring

lemma area_eq (x : Plane) (hx : x ∈ interior F.body) :
    twiceArea (cyclic F) (facets F x) = 2 * F.polarArea x := by
  rw [← F.model_eq x hx]
  unfold Fan.model
  rw [Finset.mul_sum, ← Equiv.sum_comp (cyclic F) (fun i => 2 * F.term x i)]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [prevNext] using det_eq F x (cyclic F i)

lemma correction_eq (x v : Plane) (hx : x ∈ interior F.body) (i : ι) :
    det (facets F x (F.prev i)) (facets F x i) *
      (paired (facets F x (F.prev i)) (xy v) + paired (facets F x i) (xy v)) =
    -2 * F.correction x v i := by
  have ha := (F.interior_iff _).mp hx (F.prev i)
  have hb := (F.interior_iff _).mp hx i
  rw [det_eq]
  simp only [Fan.term,Fan.correction,PentagonExact.correction,Fan.slope,dot,
    paired,facets,Fan.normal,xy,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma gradient (x v : Plane) (hx : x ∈ interior F.body) :
    moment (cyclic F) (facets F x) Prod.fst * v 0 +
    moment (cyclic F) (facets F x) Prod.snd * v 1 = -2 * ∑ i, F.correction x v i := by
  unfold moment
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum,
    ← Equiv.sum_comp (cyclic F) (fun i => -2 * F.correction x v i)]
  apply Finset.sum_congr rfl
  intro i _
  have h := correction_eq F x v hx (cyclic F i)
  rw [prevNext] at h
  rw [← h]
  unfold paired xy
  ring

lemma stationary_iff_minimum (x : Plane) (hx : x ∈ interior F.body) :
    IsMinOn F.polarArea (interior F.body) x ↔
      moment (cyclic F) (facets F x) Prod.fst = 0 ∧
      moment (cyclic F) (facets F x) Prod.snd = 0 := by
  constructor
  · intro hm
    have h (v : Plane) := gradient F x v hx
    simp_rw [F.stationary x hx hm,mul_zero] at h
    exact ⟨by simpa using h ![1,0], by simpa using h ![0,1]⟩
  · rintro ⟨h₁,h₂⟩
    have hs (v : Plane) : ∑ i, F.correction x v i = 0 := by
      have h := gradient F x v hx
      rw [h₁,h₂] at h
      linarith
    intro z hz
    rcases eq_or_ne z x with rfl|hne
    · exact le_refl (F.polarArea z)
    exact (F.strictMinimum x hx hs z hz hne).le

lemma normalizedStationarity (o z : Plane) (ho : o ∈ interior F.body) (hz : z ∈ interior F.body) :
    IsMinOn F.polarArea (interior F.body) z ↔
      critical (cyclic F) (facets F o) (xy (z-o)) := by
  have hp (i : ι) : 0 < gap (facets F o) i (xy (z-o)) := by
    rw [normalizedGap F o z ho]
    exact div_pos ((F.interior_iff z).mp hz i) ((F.interior_iff o).mp ho i)
  have ha : 0 < F.polarArea z := by
    rw [F.area_formula z hz]
    have hs := (F.interior_iff z).mp hz
    exact Finset.sum_pos (fun i _ => div_pos (div_pos (F.pos i) (mul_pos (hs _) (hs _)))
      (by norm_num)) Finset.univ_nonempty
  rw [stationary_iff_minimum F z hz]
  unfold critical
  rw [normalizedChart F o z ho hz]
  constructor
  · intro hm
    refine ⟨fun i => isUnit_iff_ne_zero.mpr (hp i).ne',?_,hm⟩
    unfold mass
    rw [area_eq F z hz]
    exact isUnit_iff_ne_zero.mpr (by positivity)
  exact fun h => h.2.2

theorem incidenceModel (o : Plane) (ho : o ∈ interior F.body) :
    (∀ z, z ∈ F.body ↔ ∀ i, paired (facets F o i) (xy (z-o)) ≤ 1) ∧
    (∀ z ∈ interior F.body, (∀ i, 0 < gap (facets F o) i (xy (z-o))) ∧
      F.polarArea z = twiceArea (cyclic F) (chart (facets F o) (xy (z-o))) / 2 ∧
      (IsMinOn F.polarArea (interior F.body) z ↔ critical (cyclic F) (facets F o) (xy (z-o)))) ∧
    (∃! z, z ∈ interior F.body ∧ IsMinOn F.polarArea (interior F.body) z) ∧
    (∀ z ∈ frontier F.body, Filter.Tendsto F.polarArea
      (nhdsWithin z (interior F.body)) Filter.atTop) ∧
    (∀ z ∈ interior F.body, ∀ v : Plane, v ≠ 0 →
      0 < ∑ i, F.curvature z v i ∧
      HasDerivAt (deriv fun t : ℝ => F.polarArea (z+t • v)) (∑ i, F.curvature z v i) 0) ∧
    (∀ (R : Type) [CommRing R] (a : ι → R × R) (x : R × R),
      (∀ i, IsUnit (1 - paired (a i) x)) →
      (differential (cyclic F) a x (1,0) = 0 ∧ differential (cyclic F) a x (0,1) = 0 ↔
      moment (cyclic F) (chart a x) Prod.fst = 0 ∧ moment (cyclic F) (chart a x) Prod.snd = 0)) := by
  refine ⟨fun z => inside F o z ho,?_,F.uniqueMinimum ⟨o,ho⟩,F.boundary,
    fun z hz v hv => F.hessian_positive z v hz hv,fun _ _ a x hs => stationaryIff _ a x hs⟩
  intro z hz
  refine ⟨?_,?_,normalizedStationarity F o z ho hz⟩
  · intro i
    rw [normalizedGap F o z ho]
    exact div_pos ((F.interior_iff z).mp hz i) ((F.interior_iff o).mp ho i)
  · rw [normalizedChart F o z ho hz,area_eq F z hz]
    ring

end PolarVolumes.Incidence
