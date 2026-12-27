import Results.PolarMoment
import Results.ConeHessian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section
namespace PolarVolumes.Transverse
open Topology Area ReebSlice Comparison Truncation GoodCone Set MeasureTheory
open PentagonToric (Vec)
open scoped Pointwise
variable {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι) (v : ι → Vec)

/-- Coordinates on the annihilator of the height-three Reeb vector,
translated by one third of the primitive height covector. -/
def lift (z y : Plane) : ℝ × Plane := (1/3-dot z y,y)
def body (z : Plane) := {y : Plane | lift z y ∈ dual v}

theorem normalized (z y : Plane) : pairing (direction z) (lift z y) = 1 := by
  rw [dir_pair]; simp [lift]

omit [Fintype ι] [Nonempty ι] in
theorem full_section (z : Plane) :
    lift z '' body v z = {u ∈ dual v | pairing (direction z) u = 1} := by
  ext u
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy,normalized _ _⟩
  · rintro ⟨hu,he⟩
    rw [dir_pair] at he
    have e : lift z u.2 = u := Prod.ext (by change 1/3-dot z u.2 = u.1; linarith) rfl
    exact ⟨u.2,show lift z u.2 ∈ dual v by rw [e]; exact hu,e⟩

variable (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
include hv

omit [Fintype ι] [Nonempty ι] in
theorem description (z : Plane) :
    body v z = {y : Plane | ∀ i, dot (F.p i-z) (-y) ≤ 1/3} := by
  ext y
  simp only [body,lift,dual,mem_ofPred_eq,hv]
  apply forall_congr'
  intro i
  simp [dot]
  constructor <;> intro h <;> linarith

omit [Fintype ι] [Nonempty ι] in
theorem rescale (z : Plane) :
    body v z = (-(1/3:ℝ)) • F.translatedPolar z := by
  rw [description F v hv,← positive_section F z 1 (1/3) (by constructor <;> norm_num)]
  ext y
  simp [sectionBody]; intros; norm_num

omit [Fintype ι] [Nonempty ι] in
theorem convex (z : Plane) : Convex ℝ (body v z) := by
  rw [description F v hv]
  intro a ha b hb s t hs ht h i
  have hh := add_le_add (mul_le_mul_of_nonneg_left (ha i) hs)
    (mul_le_mul_of_nonneg_left (hb i) ht)
  rw [show dot (F.p i - z) (-(s • a + t • b)) =
    s * dot (F.p i - z) (-a) + t * dot (F.p i - z) (-b) by simp [dot];ring]
  exact hh.trans (by linarith)

omit [Nonempty ι] in
theorem open_target (z : Plane) :
    interior (body v z) = {y : Plane | ∀ i, 0 < form (v i) (lift z y)} := by
  have ho : IsOpen {y : Plane | ∀ i, 0 < form (v i) (lift z y)} := by
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    simp_rw [hv]
    unfold lift dot
    fun_prop
  refine Subset.antisymm ?_ (interior_maximal (by
    intro y hy i
    exact (hy i).le) ho)
  intro y hy i
  have ht : Continuous (fun t : ℝ => t • y) := by fun_prop
  have hn : ∀ᶠ t : ℝ in nhds 1, t • y ∈ body v z :=
    (ht.tendsto 1).eventually (mem_interior_iff_mem_nhds.mp (by simpa using hy))
  obtain ⟨t,hh,ht'⟩ := (Filter.Eventually.and
    (hn.filter_mono (nhdsWithin_le_nhds (s := Ioi (1:ℝ))))
    (show ∀ᶠ t : ℝ in nhdsWithin 1 (Ioi 1), 1 < t from self_mem_nhdsWithin)).exists
  have hi : 0 ≤ form (v i) (lift z (t • y)) := hh i
  rw [hv] at hi ⊢
  have he : (lift z (t • y)).1 + dot (F.p i) (lift z (t • y)).2 =
      1/3 + t * ((lift z y).1 + dot (F.p i) (lift z y).2 - 1/3) := by
    simp [lift,dot]
    ring
  rw [he] at hi
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ t by linarith) h]

omit [Nonempty ι] in
theorem zero_interior (z : Plane) : (0:Plane) ∈ interior (body v z) := by
  rw [description F v hv]
  let S := {y : Plane | ∀ i, dot (F.p i-z) (-y) < 1/3}
  have ho : IsOpen S := by
    simp only [S,ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt _ continuous_const
    unfold dot
    fun_prop
  have hs : (0:Plane) ∈ S := by intro i; norm_num [dot]
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ho.mem_nhds hs)
    (show S ⊆ {y : Plane | ∀ i, dot (F.p i-z) (-y) ≤ 1/3} from fun _ h i => (h i).le))

theorem compact (z : Plane) (hz : z ∈ interior F.body) : IsCompact (body v z) := by
  rw [rescale F v hv]
  exact (PolarMoment.polar_compact F z hz).image
    (show Continuous (fun y : Plane => (-(1/3:ℝ)) • y) by fun_prop)

omit [Fintype ι] [Nonempty ι] in
theorem measure (z : Plane) :
    (volume (body v z)).toReal = F.polarArea z / 9 := by
  rw [rescale F v hv,Measure.addHaar_smul]
  simp only [Plane,Module.finrank_pi,Fintype.card_fin,neg_sq,abs_of_nonneg (sq_nonneg (1/3:ℝ)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg (1/3:ℝ)),Fan.polarArea]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem moment (z : Plane) (j : Fin 2)
    (h : (∫ y in F.translatedPolar z, y j) = 0) :
    (∫ y in body v z, y j) = 0 := by
  rw [rescale F v hv]
  have e := Measure.setIntegral_comp_smul (volume : Measure Plane) (fun y => y j)
    (F.translatedPolar z) (show -(1/3:ℝ) ≠ 0 by norm_num)
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,h,mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)


theorem centered (z : Plane) (hz : z ∈ interior F.body)
    (hm : IsMinOn F.polarArea (interior F.body) z) :
    Convex ℝ (body v z) ∧ IsCompact (body v z) ∧ (0:Plane) ∈ interior (body v z) ∧
      PolarMoment.Balanced (body v z) := by
  have hc := compact F v hv z hz
  have hi : IntegrableOn (fun y : Plane => y) (body v z) volume :=
    continuous_id.continuousOn.integrableOn_compact hc
  have hp : 0 < (volume (body v z)).toReal := by
    rw [measure F v hv]
    exact div_pos (PolarMoment.positive_area F z hz) (by norm_num)
  have h (k : Fin 2) : (∫ y in body v z, y k) = 0 :=
    moment F v hv z k (((PolarMoment.balanced F z hz hm).2.2.2.1 k).2)
  have he : (∫ y in body v z, y) = 0 := by
    funext k
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) k).integral_comp_comm
      hi).symm.trans (h k)
  refine ⟨convex F v hv z,hc,zero_interior F v hv z,hp,hc.measure_ne_top,hi,
    fun k => ⟨(continuous_apply k).continuousOn.integrableOn_compact hc,h k⟩,he,?_⟩
  rw [PolarMoment.barycenter,he,smul_zero]

omit hv in
theorem minimum {z : Plane} {r d : ℕ} {orbit : Set Flow.T₃} (h : Statement F z r d orbit) :
    IsMinOn F.polarArea (interior F.body) z := by
  intro w hw
  change F.polarArea z ≤ F.polarArea w
  have e := ENNReal.toReal_mono (show volume (trunc F w 1) ≠ ⊤ from by
    exact (cone_finite F w hw 1 (by norm_num)).ne) (h.2.2.1 w (interior_subset hw)).1
  linarith [unit_factor F z h.1,unit_factor F w hw]

omit hv in
theorem pentagon :
    ∃ z, Statement PentagonGeometry.fan z 3 11 univ ∧
      Minimizes PentagonToric.ray (direction z) ∧
      PolarMoment.Balanced (body PentagonToric.ray z) := by
  obtain ⟨z,h,hm⟩ := ReebSlice.pentagon
  exact ⟨z,h,hm,(centered _ _ GoodCone.Pentagon.dual_eq z h.1
    (minimum _ h)).2.2.2⟩

omit hv in
theorem hexagon :
    ∃ t ∈ Ioo (0:ℝ) 1, HexagonExact.poly t = 0 ∧
      Statement HexagonFan.fan ![1,3*t] 2 3 Flow.diagonal ∧
      Minimizes HexagonToric.ray ![3,9*t,3] ∧
      PolarMoment.Balanced (body HexagonToric.ray ![1,3*t]) := by
  obtain ⟨t,ht,he,h,hm⟩ := ReebSlice.hexagon
  exact ⟨t,ht,he,h,hm,(centered _ _ GoodCone.Hexagon.dual_eq _ h.1
    (minimum _ h)).2.2.2⟩


open ConeHessian

/-- Actual coordinate derivatives in height-first dual order. -/
def gradient (f : Space → ℝ) (x : Space) : ℝ × Plane :=
  (direct f (axis 2) x, ![direct f (axis 0) x,direct f (axis 1) x])

variable {φ : Plane → ℝ} {q : Plane → Plane} {H : Plane → Mat}

omit hv [Fintype ι] [Nonempty ι] in
lemma gradient_eq (c : SecondOrder φ q H) (z : Plane) (x : Space) :
    gradient (cone z φ) x = cone z φ x • lift z (q (transverse z x)) := by
  have hg : lift z (q (transverse z x)) = logGradient (cone z φ) x := (cone_gradient c z x).symm
  have hp : cone z φ x ≠ 0 := (Real.exp_pos _).ne'
  rw [hg]
  apply Prod.ext
  · simp [gradient, logGradient, mul_div_cancel₀ _ hp]
  · funext i
    fin_cases i <;> simp [gradient, logGradient, mul_div_cancel₀ _ hp]

omit [Nonempty ι] in
theorem section_image (c : SecondOrder φ q H) (z : Plane)
    (hq : range q = interior (body v z)) :
    range (logGradient (cone z φ)) =
      {u : ℝ × Plane | (∀ i, 0 < form (v i) u) ∧ pairing (direction z) u = 1} := by
  rw [gradient_section c,hq,open_target F v hv]
  change lift z '' _ = _
  ext u
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy,normalized _ _⟩
  · rintro ⟨h,he⟩
    rw [dir_pair] at he
    have e : lift z u.2 = u := Prod.ext (by change 1/3-dot z u.2 = u.1; linarith) rfl
    exact ⟨u.2,fun i => by rw [e]; exact h i,e⟩

omit [Fintype ι] [Nonempty ι] in
lemma scaled (a : ℝ) (u : ℝ × Plane) (i : ι) :
    form (v i) (a • u) = a * form (v i) u := by
  simp [hv,dot]
  ring

theorem gradient_image (c : SecondOrder φ q H) (z : Plane) (hz : z ∈ interior F.body)
    (hq : range q = interior (body v z)) :
    range (gradient (cone z φ)) = {u : ℝ × Plane | ∀ i, 0 < form (v i) u} := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩ i
    rw [gradient_eq c,scaled F v hv]
    have ht : q (transverse z x) ∈ range q := mem_range_self _
    rw [hq,open_target F v hv] at ht
    exact mul_pos (Real.exp_pos _) (ht i)
  intro hu
  let a := pairing (direction z) u
  have hn : u ≠ 0 := by
    intro e
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hi := hu i
    simp [e,hv,dot] at hi
  have ha : 0 < a := (positive_iff F v hv z).mpr hz u (fun i => (hu i).le) hn
  have ho : a⁻¹ • u ∈ range (logGradient (cone z φ)) := by
    rw [section_image F v hv c z hq]
    constructor
    · intro i
      rw [scaled F v hv]
      exact mul_pos (inv_pos.mpr ha) (hu i)
    · rw [show pairing (direction z) (a⁻¹ • u) = a⁻¹ * pairing (direction z) u by
        simp only [pairing,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]; ring]
      exact inv_mul_cancel₀ ha.ne'
  obtain ⟨x,hx⟩ := ho
  let t := Real.log (a / cone z φ x)
  have hp : 0 < cone z φ x := Real.exp_pos _
  have et : Real.exp t * cone z φ x = a := by
    rw [Real.exp_log (div_pos ha hp),div_mul_cancel₀ _ hp.ne']
  have es : transverse z (x+t • direction z) = transverse z x := by
    funext i
    fin_cases i <;> simp [transverse,direction] <;> ring
  refine ⟨x+t • direction z,?_⟩
  rw [gradient_eq c,es,ConeHessian.homogeneous,et]
  have e : lift z (q (transverse z x)) = a⁻¹ • u := (cone_gradient c z x).symm.trans hx
  rw [e,smul_inv_smul₀ ha.ne']


omit [Nonempty ι] in
theorem interior_dual :
    interior (dual v) = {u : ℝ × Plane | ∀ i, 0 < form (v i) u} := by
  have ho : IsOpen {u : ℝ × Plane | ∀ i, 0 < form (v i) u} := by
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    unfold form
    fun_prop
  refine Subset.antisymm ?_ (interior_maximal (by
    intro u hu i
    exact (hu i).le) ho)
  intro u hu i
  have ht : Continuous (fun t : ℝ => (u.1 - t,u.2)) := by fun_prop
  have hn : ∀ᶠ t : ℝ in nhds 0, (u.1 - t,u.2) ∈ dual v :=
    (ht.tendsto 0).eventually (mem_interior_iff_mem_nhds.mp (by simpa using hu))
  obtain ⟨t,hh,ht'⟩ := (Filter.Eventually.and
    (hn.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    (show ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), 0 < t from self_mem_nhdsWithin)).exists
  have hi := hh i
  rw [hv] at hi ⊢
  dsimp at hi
  linarith

theorem full_gradient (c : SecondOrder φ q H) (z : Plane) (hz : z ∈ interior F.body)
    (hq : range q = interior (body v z)) :
    range (gradient (cone z φ)) = interior (dual v) :=
  (gradient_image F v hv c z hz hq).trans (interior_dual F v hv).symm

#print axioms full_gradient
#print axioms pentagon
#print axioms hexagon
end PolarVolumes.Transverse
