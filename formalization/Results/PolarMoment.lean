import Results.Model
import Results.PentagonGeometry
import Results.HexagonExact
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace PolarVolumes.PolarMoment
open Area Fields Incidence MeasureTheory Set
open scoped ENNReal

theorem low_compact : IsCompact low := by
  have hc : IsClosed low := (isClosed_le continuous_const (continuous_apply 1)).inter
    ((isClosed_le (continuous_apply 1) (continuous_apply 0)).inter
      (isClosed_le (continuous_apply 0) continuous_const))
  refine (isCompact_Icc (a := (0 : Plane)) (b := 1)).of_isClosed_subset hc ?_
  rintro x ⟨a,b,c⟩
  constructor <;> intro j <;> fin_cases j
  · exact a.trans b
  · exact a
  · exact c
  · exact b.trans c

theorem low_integrable (k : Fin 2) :
    IntegrableOn (fun x : Plane => x k) low volume :=
  (continuous_apply k).continuousOn.integrableOn_compact low_compact

def aff (a b c d : ℝ) (z : Plane) (x : Plane) : Plane := mv a b c d x + z

theorem det_mv (a b c d : ℝ) : (mv a b c d).det = a*d-b*c := by
  rw [mv,LinearMap.det_toLin',Matrix.det_fin_two]
  rfl

theorem integral_aff (a b c d : ℝ) (z : Plane) (h : 0 < a*d-b*c) (f : Plane → ℝ) :
    (∫ x in aff a b c d z '' low, f x) =
      (a*d-b*c) * ∫ x in low, f (aff a b c d z x) := by
  let L := (mv a b c d).toContinuousLinearMap
  have hj : IsUnit (mv a b c d).det := by rw [det_mv]; exact isUnit_iff_ne_zero.mpr h.ne'
  have hi : InjOn (aff a b c d z) low := by
    intro x _ y _ he
    unfold aff at he
    have he' := add_right_cancel he
    apply (LinearMap.equivOfIsUnitDet hj).injective
    simpa only [LinearMap.equivOfIsUnitDet_apply] using he'
  have he : ∀ x ∈ low, HasFDerivWithinAt (aff a b c d z) L low x :=
    fun _ _ => (L.hasFDerivAt.add_const z).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume low_compact.measurableSet he hi]
  have hd : L.det = a*d-b*c := det_mv a b c d
  simp only [hd,abs_of_pos h,smul_eq_mul,integral_const_mul]

/-- Cyclic permutation of the three vertices of the standard lower triangle. -/
def spin : Plane → Plane := aff 0 (-1) 1 (-1) ![1,0]

theorem spin_zero (x : Plane) : spin x 0 = 1-x 1 := by
  simp [spin,aff,mv_zero]; ring

theorem spin_one (x : Plane) : spin x 1 = x 0-x 1 := by
  simp [spin,aff,mv_one]; ring

theorem spin_low : spin '' low = low := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hy,hz⟩,rfl⟩
    simp only [low,mem_ofPred_eq,spin_one,spin_zero]
    exact ⟨sub_nonneg.mpr hy,by linarith,by linarith⟩
  · rintro ⟨hx,hy,hz⟩
    refine ⟨![1+y 1-y 0,1-y 0],⟨?_,?_,?_⟩,?_⟩
    · simpa using sub_nonneg.mpr hz
    · simp; linarith
    · simp; linarith
    · apply plane_ext <;> simp [spin_zero,spin_one]

theorem integral_spin (k : Fin 2) :
    (∫ x in low, x k) = ∫ x in low, spin x k := by
  have h := integral_aff 0 (-1) 1 (-1) ![1,0] (by norm_num) (fun x => x k)
  have he := spin_low
  unfold spin at he
  rw [he] at h
  simpa [spin] using h

theorem low_moments :
    (∫ x in low, x 0) = (1/3:ℝ) ∧ (∫ x in low, x 1) = (1/6:ℝ) := by
  have h₀ := integral_spin 0
  have h₁ := integral_spin 1
  have hi : IntegrableOn (fun _ : Plane => (1:ℝ)) low volume :=
    continuous_const.continuousOn.integrableOn_compact low_compact
  simp only [spin_zero] at h₀
  simp only [spin_one] at h₁
  rw [integral_sub hi (low_integrable 1),setIntegral_const,measureReal_def,low_vol,
    ENNReal.toReal_ofReal (by norm_num),smul_eq_mul,mul_one] at h₀
  rw [integral_sub (low_integrable 0) (low_integrable 1)] at h₁
  constructor <;> linarith

def parametrization (p q : Plane) : Plane → Plane :=
  aff (p 0) (q 0-p 0) (p 1) (q 1-p 1) 0

theorem param_apply (p q x : Plane) (k : Fin 2) :
    parametrization p q x k = p k*x 0 + (q k-p k)*x 1 := by
  fin_cases k <;> simp [parametrization,aff,mv_zero,mv_one]

theorem triangle (p q : Plane) : tri p q = parametrization p q '' low := by
  ext y
  constructor
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨![a+b,b],⟨hb,le_add_of_nonneg_left ha,hab⟩,?_⟩
    funext k
    simp [param_apply]; ring
  · rintro ⟨x,⟨ha,hb,hc⟩,rfl⟩
    refine ⟨x 0-x 1,x 1,sub_nonneg.mpr hb,ha,by linarith,?_⟩
    funext k
    simp [param_apply]; ring

theorem tri_compact (p q : Plane) : IsCompact (tri p q) := by
  rw [triangle]
  apply low_compact.image
  unfold parametrization aff
  exact ((mv _ _ _ _).continuous_of_finiteDimensional).add continuous_const

theorem tri_moment (p q : Plane) (h : 0 < wedge p q) (k : Fin 2) :
    (∫ x in tri p q, x k) = wedge p q * (p k+q k) / 6 := by
  have e : p 0*(q 1-p 1) - (q 0-p 0)*p 1 = wedge p q := by unfold wedge; ring
  have h' := integral_aff (p 0) (q 0-p 0) (p 1) (q 1-p 1) 0 (e.symm ▸ h) (fun x => x k)
  rw [triangle]
  refine h'.trans ?_
  change _ * (∫ x in low, parametrization p q x k) = _
  simp only [param_apply]
  rw [integral_add (Integrable.const_mul (low_integrable 0) (p k))
    (Integrable.const_mul (low_integrable 1) (q k-p k)),integral_const_mul,
    integral_const_mul,low_moments.1,low_moments.2,e]
  ring

variable {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι)

def cell (z : Plane) (i : ι) := sector (fun j => F.p j-z) i

omit [Fintype ι] [Nonempty ι] in
theorem normal_pos (z : Plane) (h : ∀ i, 0 < F.slack i z) (i : ι) :
    0 < wedge (F.normal (F.prev i) z) (F.normal i z) := by
  rw [F.normal_det]
  exact div_pos (F.pos i) (mul_pos (h _) (h _))

omit [Fintype ι] [Nonempty ι] in
theorem cell_triangle (z : Plane) (h : ∀ i, 0 < F.slack i z) (i : ι) :
    cell F z i = tri (F.normal (F.prev i) z) (F.normal i z) := by
  have sup (k j : ι) : dot (F.p j-z) (F.normal k z) ≤ 1 := by
    rw [Fan.normal,dot_smul,Fan.dot_sub,inv_mul_le_iff₀ (h k),mul_one,Fan.slack]
    linarith only [F.support k j]
  apply sector_eq i _ _ (normal_pos F z h i)
  · have eq := F.face (F.prev i)
    rw [F.ends] at eq
    rw [Fan.normal,dot_smul,Fan.dot_sub,eq]
    exact inv_mul_cancel₀ (h _).ne'
  · rw [Fan.normal,dot_smul,Fan.dot_sub]
    exact inv_mul_cancel₀ (h _).ne'
  · exact sup _
  · exact sup _
  · intro y hy
    simp only [Fan.dot_sub,sub_le_sub_iff_right] at hy
    obtain ⟨hl,hr⟩ := F.dir i y hy
    constructor
    · convert mul_nonneg (inv_nonneg.mpr (h (F.prev i)).le) hl using 1
      simp [Fan.normal,wedge]; ring
    · convert mul_nonneg (inv_nonneg.mpr (h i).le) hr using 1
      simp [Fan.normal,wedge]; ring

theorem polar_union (z : Plane) : F.translatedPolar z = ⋃ i, cell F z i := by
  rw [F.polar_eq]
  ext y
  rw [mem_iUnion]
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => dot (F.p j-z) y)
      Finset.univ_nonempty
    exact ⟨i,h i,fun j => hi j (Finset.mem_univ _)⟩
  · rintro ⟨i,hi,h⟩ j
    exact (h j).trans hi

theorem polar_compact (z : Plane) (hz : z ∈ interior F.body) :
    IsCompact (F.translatedPolar z) := by
  rw [polar_union]
  apply isCompact_iUnion
  intro i
  rw [cell_triangle F z ((F.interior_iff _).mp hz)]
  exact tri_compact _ _

theorem polar_integrable (z : Plane) (hz : z ∈ interior F.body) (k : Fin 2) :
    IntegrableOn (fun x : Plane => x k) (F.translatedPolar z) volume :=
  (continuous_apply k).continuousOn.integrableOn_compact (polar_compact F z hz)

theorem first_moment (z : Plane) (hz : z ∈ interior F.body) (k : Fin 2) :
    (∫ y in F.translatedPolar z, y k) =
      ∑ i, wedge (F.normal (F.prev i) z) (F.normal i z) *
        (F.normal (F.prev i) z k + F.normal i z k) / 6 := by
  have h := (F.interior_iff _).mp hz
  have hi := polar_integrable F z hz k
  have hm (i : ι) : NullMeasurableSet (cell F z i) volume := by
    rw [cell_triangle F z h]
    exact (tri_compact _ _).measurableSet.nullMeasurableSet
  have hd : Pairwise (Function.onFun (AEDisjoint volume) (cell F z)) := by
    intro i j hij
    apply measure_mono_null _ (tie_null (F.p i-z) (F.p j-z)
      (fun e => hij (F.inj (sub_left_inj.mp e))))
    intro y hy
    exact le_antisymm (hy.2.2 i) (hy.1.2 j)
  rw [polar_union] at hi ⊢
  rw [integral_iUnion_ae hm hd hi,tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cell_triangle F z h, tri_moment _ _ (normal_pos F z h i)]

/-- The transverse body is a full dimensional compact convex body containing
the origin in its interior. Its zero first moment is an actual integral condition. -/
theorem body (z : Plane) (hz : z ∈ interior F.body) :
    IsCompact (F.translatedPolar z) ∧ Convex ℝ (F.translatedPolar z) ∧
      (0 : Plane) ∈ interior (F.translatedPolar z) := by
  refine ⟨polar_compact F z hz,?_⟩
  rw [F.polar_eq]
  constructor
  · intro x hx y hy a b ha hb hab i
    rw [dot_add,dot_smul,dot_smul]
    have hs := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)
    simpa only [mul_one,hab] using hs
  · let U := {y : Plane | ∀ i, dot (F.p i - z) y < 1}
    have ho : IsOpen U := by
      simp only [U,ofPred_forall]
      exact isOpen_iInter_of_finite (fun i => isOpen_lt
        (show Continuous (fun y => dot (F.p i-z) y) by unfold dot; fun_prop)
        continuous_const)
    have hu : U ⊆ polar (fun i => F.p i-z) := fun _ hy i => (hy i).le
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      (ho.mem_nhds (show (0 : Plane) ∈ U by simp [U,dot])) hu)

theorem determinant_moment (z : Plane) (hz : z ∈ interior F.body)
    (k : Fin 2) (f : ℝ × ℝ → ℝ) (hf : ∀ y : Plane, f (xy y) = y k) :
    (∫ y in F.translatedPolar z, y k) =
      moment (cyclic F) (facets F z) f / 6 := by
  rw [first_moment F z hz,moment,Finset.sum_div]
  rw [← Equiv.sum_comp (cyclic F) (fun i =>
    wedge (F.normal (F.prev i) z) (F.normal i z) *
      (F.normal (F.prev i) z k + F.normal i z k) / 6)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [prevNext,facets,hf]
  rfl

theorem coordinate_minimum_iff (z : Plane) (hz : z ∈ interior F.body) :
    IsMinOn F.polarArea (interior F.body) z ↔
      (∫ y in F.translatedPolar z, y 0) = 0 ∧
      (∫ y in F.translatedPolar z, y 1) = 0 := by
  rw [stationary_iff_minimum F z hz,determinant_moment F z hz 0 Prod.fst (fun _ => rfl),
    determinant_moment F z hz 1 Prod.snd (fun _ => rfl)]
  simp

theorem vector_integrable (z : Plane) (hz : z ∈ interior F.body) :
    IntegrableOn (fun y : Plane => y) (F.translatedPolar z) volume :=
  continuous_id.continuousOn.integrableOn_compact (polar_compact F z hz)

theorem vector_apply (z : Plane) (hz : z ∈ interior F.body) (k : Fin 2) :
    (∫ y in F.translatedPolar z, y) k = ∫ y in F.translatedPolar z, y k :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k).integral_comp_comm
    (vector_integrable F z hz)).symm

theorem vector_minimum_iff (z : Plane) (hz : z ∈ interior F.body) :
    IsMinOn F.polarArea (interior F.body) z ↔ (∫ y in F.translatedPolar z, y) = 0 := by
  rw [coordinate_minimum_iff F z hz,← vector_apply F z hz 0,← vector_apply F z hz 1]
  constructor
  · exact fun h => plane_ext h.1 h.2
  · intro e
    rw [e]
    exact ⟨rfl,rfl⟩

theorem positive_area (z : Plane) (hz : z ∈ interior F.body) : 0 < F.polarArea z := by
  rw [F.area_formula z hz]
  have hs := (F.interior_iff z).mp hz
  exact Finset.sum_pos (fun i _ => div_pos (div_pos (F.pos i) (mul_pos (hs _) (hs _)))
    (by norm_num)) Finset.univ_nonempty

def barycenter (S : Set Plane) : Plane := (volume S).toReal⁻¹ • (∫ y in S, y)

theorem barycenter_minimum_iff (z : Plane) (hz : z ∈ interior F.body) :
    IsMinOn F.polarArea (interior F.body) z ↔ barycenter (F.translatedPolar z) = 0 := by
  have hp : (volume (F.translatedPolar z)).toReal ≠ 0 := (positive_area F z hz).ne'
  rw [vector_minimum_iff F z hz,barycenter,smul_eq_zero]
  simp [hp]

def Balanced (S : Set Plane) : Prop :=
  0 < (volume S).toReal ∧ volume S ≠ ∞ ∧
  IntegrableOn (fun y : Plane => y) S volume ∧
  (∀ k : Fin 2, IntegrableOn (fun y : Plane => y k) S volume ∧ (∫ y in S, y k) = 0) ∧
  (∫ y in S, y) = 0 ∧ barycenter S = 0

theorem balanced (z : Plane) (hz : z ∈ interior F.body)
    (hm : IsMinOn F.polarArea (interior F.body) z) : Balanced (F.translatedPolar z) := by
  have hv := (vector_minimum_iff F z hz).mp hm
  refine ⟨positive_area F z hz,(polar_compact F z hz).measure_ne_top,vector_integrable F z hz,
    fun k => ⟨polar_integrable F z hz k,?_⟩,hv,(barycenter_minimum_iff F z hz).mp hm⟩
  rw [← vector_apply F z hz k,hv]
  rfl

theorem pentagon :
    ∃ z ∈ interior PentagonGeometry.fan.body,
      IsMinOn PentagonGeometry.fan.polarArea (interior PentagonGeometry.fan.body) z ∧
      Balanced (PentagonGeometry.fan.translatedPolar z) := by
  obtain ⟨z,hz,_,_,_,_,hm,_⟩ := PentagonGeometry.attained
  have h : IsMinOn PentagonGeometry.fan.polarArea (interior PentagonGeometry.fan.body) z :=
    fun w hw => (hm w hw).1
  exact ⟨z,hz,h,balanced _ z hz h⟩

theorem hexagon :
    ∃ t ∈ Ioo (0 : ℝ) 1, HexagonExact.poly t = 0 ∧
      ![1,3*t] ∈ interior HexagonFan.fan.body ∧
      IsMinOn HexagonFan.fan.polarArea (interior HexagonFan.fan.body) ![1,3*t] ∧
      Balanced (HexagonFan.fan.translatedPolar ![1,3*t]) := by
  obtain ⟨t,ht,_,he,hz,hv,hm⟩ := HexagonExact.polarMinimum.1
  have h : IsMinOn HexagonFan.fan.polarArea (interior HexagonFan.fan.body) ![1,3*t] := by
    intro w hw
    change HexagonFan.fan.polarArea ![1,3*t] ≤ HexagonFan.fan.polarArea w
    rw [hv]
    exact (hm w hw).1
  exact ⟨t,ht,he,hz,h,balanced _ _ hz h⟩

#print axioms body
#print axioms low_moments
#print axioms tri_moment
#print axioms determinant_moment
#print axioms vector_minimum_iff
#print axioms barycenter_minimum_iff
#print axioms balanced
#print axioms pentagon
#print axioms hexagon
end PolarVolumes.PolarMoment

