import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

open MeasureTheory Set Matrix
open scoped ENNReal

namespace PolarVolumes.Area
noncomputable section
abbrev Plane := Fin 2 → ℝ

def low : Set Plane := {x | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ 1}
def high : Set Plane := {x | 0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ 1}

def mv (a b c d : ℝ) : Plane →ₗ[ℝ] Plane := Matrix.toLin' !![a,b;c,d]

theorem mv_zero (a b c d : ℝ) (x : Plane) : mv a b c d x 0 = a*x 0 + b*x 1 := by
  simp [mv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mv_one (a b c d : ℝ) (x : Plane) : mv a b c d x 1 = c*x 0 + d*x 1 := by
  simp [mv, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem plane_ext {x y : Plane} (h : x 0 = y 0) (k : x 1 = y 1) : x = y := by
  funext j
  fin_cases j
  · exact h
  · exact k

theorem image_vol (a b c d : ℝ) (S : Set Plane) :
    volume (mv a b c d '' S) = ENNReal.ofReal |a*d-b*c| * volume S := by
  rw [Measure.addHaar_image_linearMap, mv, LinearMap.det_toLin', Matrix.det_fin_two]
  rfl

theorem line_null (a b : ℝ) : volume {x : Plane | ∃ t : ℝ, x 0 = a*t ∧ x 1 = b*t} = 0 := by
  apply measure_mono_null (t := mv a 0 b 0 '' univ)
  · rintro x ⟨t,h,k⟩
    refine ⟨![t,0],mem_univ _,?_⟩
    apply plane_ext <;> simp [mv_zero,mv_one,h,k]
  · rw [image_vol]; simp

theorem low_vol : volume low = ENNReal.ofReal (1/2) := by
  have eq : mv 0 1 1 0 '' low = high := by
    ext x
    constructor
    · rintro ⟨u,⟨h,k,l⟩,rfl⟩
      simp only [high,mem_ofPred_eq,mv_zero,mv_one,zero_mul,one_mul,zero_add,add_zero]
      exact ⟨h,k,l⟩
    · rintro ⟨h,k,l⟩
      refine ⟨![x 1,x 0],⟨h,k,l⟩,?_⟩
      apply plane_ext <;> simp [mv_zero,mv_one]
  have vol : volume high = volume low := by rw [← eq,image_vol]; norm_num
  have n : volume (low ∩ high) = 0 := by
    apply measure_mono_null _ (line_null 1 1)
    rintro x ⟨⟨_,h,_⟩,⟨_,k,_⟩⟩
    exact ⟨x 1,by rw [one_mul]; exact le_antisymm k h, by rw [one_mul]⟩
  have sq : low ∪ high = Icc (0 : Plane) 1 := by
    ext x
    constructor
    · rintro (⟨h,k,l⟩ | ⟨h,k,l⟩)
      · constructor <;> intro j <;> fin_cases j
        · exact h.trans k
        · exact h
        · exact l
        · exact k.trans l
      · constructor <;> intro j <;> fin_cases j
        · exact h
        · exact h.trans k
        · exact k.trans l
        · exact l
    · rintro ⟨h,k⟩
      rcases le_total (x 1) (x 0) with he|he
      · exact Or.inl ⟨h 1,he,k 0⟩
      · exact Or.inr ⟨h 0,he,k 1⟩
  have m : MeasurableSet high := by
    exact (isClosed_le continuous_const (continuous_apply 0) |>.inter
      ((isClosed_le (continuous_apply 0) (continuous_apply 1)).inter
        (isClosed_le (continuous_apply 1) continuous_const))).measurableSet
  have e := measure_union_add_inter (μ := volume) low m
  rw [sq,Real.volume_Icc_pi,n,vol] at e
  norm_num at e
  have h : volume low ≠ ∞ := by intro h; simp [h] at e
  have h' := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add h h, ENNReal.toReal_one] at h'
  rw [← ENNReal.ofReal_toReal h]
  congr 1
  linarith


def wedge (p q : Plane) : ℝ := p 0*q 1-p 1*q 0
def dot (p q : Plane) : ℝ := p 0*q 0+p 1*q 1

def tri (p q : Plane) : Set Plane :=
  {y | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧ y = a • p + b • q}

theorem tri_vol (p q : Plane) :
    volume (tri p q) = ENNReal.ofReal (|wedge p q|/2) := by
  have eq : tri p q = mv (p 0) (q 0-p 0) (p 1) (q 1-p 1) '' low := by
    ext y
    constructor
    · rintro ⟨a,b,ha,hb,hab,rfl⟩
      refine ⟨![a+b,b],⟨hb,le_add_of_nonneg_left ha,hab⟩,?_⟩
      apply plane_ext <;> simp [mv_zero,mv_one] <;> ring
    · rintro ⟨u,⟨hu,hv,hw⟩,rfl⟩
      refine ⟨u 0-u 1,u 1,sub_nonneg.mpr hv,hu,by linarith,?_⟩
      apply plane_ext <;> simp [mv_zero,mv_one] <;> ring
  rw [eq,image_vol,low_vol, show p 0*(q 1-p 1)-(q 0-p 0)*p 1 = wedge p q by
    unfold wedge; ring, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

lemma dot_add (p q r : Plane) : dot p (q+r) = dot p q + dot p r := by
  simp [dot]; ring

lemma dot_smul (p q : Plane) (a : ℝ) : dot p (a • q) = a*dot p q := by
  simp [dot]; ring

lemma wedge_add_left (p q r : Plane) : wedge (p+q) r = wedge p r + wedge q r := by
  simp [wedge]; ring

lemma wedge_add_right (p q r : Plane) : wedge p (q+r) = wedge p q + wedge p r := by
  simp [wedge]; ring

lemma coords {p q : Plane} (h : 0 < wedge p q) (y : Plane) :
    y = (wedge y q / wedge p q) • p + (wedge p y / wedge p q) • q := by
  apply plane_ext <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> unfold wedge <;> ring

lemma tie_null (p q : Plane) (h : p ≠ q) :
    volume {y : Plane | dot p y = dot q y} = 0 := by
  apply measure_mono_null _ (line_null (p 1-q 1) (q 0-p 0))
  intro y he
  change dot p y = dot q y at he
  unfold dot at he
  by_cases h1 : p 1 = q 1
  · have hn : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr (fun e => h (plane_ext e.symm h1))
    refine ⟨y 1 / (q 0-p 0), ?_, by field_simp⟩
    rw [h1,sub_self,zero_mul]
    apply mul_left_cancel₀ hn
    rw [h1] at he
    linarith
  · have hn := sub_ne_zero.mpr h1
    refine ⟨y 0 / (p 1-q 1),by field_simp,?_⟩
    field_simp
    linarith


variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- One-sided polar constraints of a finite translated vertex list. -/
def polar (p : ι → Plane) : Set Plane := {y | ∀ i, dot (p i) y ≤ 1}

def sector (p : ι → Plane) (i : ι) : Set Plane :=
  {y | dot (p i) y ≤ 1 ∧ ∀ j, dot (p j) y ≤ dot (p i) y}

omit [Fintype ι] [Nonempty ι] in
lemma sector_eq {p : ι → Plane} (i : ι) (l r : Plane)
    (hw : 0 < wedge l r)
    (hl : dot (p i) l = 1) (hr : dot (p i) r = 1)
    (hL : ∀ j, dot (p j) l ≤ 1) (hR : ∀ j, dot (p j) r ≤ 1)
    (hc : ∀ y, (∀ j, dot (p j) y ≤ dot (p i) y) → 0 ≤ wedge l y ∧ 0 ≤ wedge y r) :
    sector p i = tri l r := by
  ext y
  constructor
  · rintro ⟨hy,hm⟩
    obtain ⟨h1,h2⟩ := hc y hm
    refine ⟨_,_,div_nonneg h2 hw.le,div_nonneg h1 hw.le,?_,coords hw y⟩
    nth_rw 1 [coords hw y] at hy
    rw [dot_add,dot_smul,dot_smul,hl,hr,mul_one,mul_one] at hy
    exact hy
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    constructor
    · rw [dot_add,dot_smul,dot_smul,hl,hr,mul_one,mul_one]
      exact hab
    · intro j
      simp only [dot_add,dot_smul,hl,hr]
      exact add_le_add (mul_le_mul_of_nonneg_left (hL j) ha) (mul_le_mul_of_nonneg_left (hR j) hb)

theorem polar_vol (p l r : ι → Plane) (inj : Function.Injective p)
    (hw : ∀ i, 0 < wedge (l i) (r i))
    (hl : ∀ i, dot (p i) (l i) = 1) (hr : ∀ i, dot (p i) (r i) = 1)
    (hL : ∀ i j, dot (p j) (l i) ≤ 1) (hR : ∀ i j, dot (p j) (r i) ≤ 1)
    (hc : ∀ i y, (∀ j, dot (p j) y ≤ dot (p i) y) →
        0 ≤ wedge (l i) y ∧ 0 ≤ wedge y (r i)) :
    volume (polar p) = ∑ i, ENNReal.ofReal (wedge (l i) (r i)/2) := by
  have eq : polar p = ⋃ i, sector p i := by
    ext y
    rw [mem_iUnion]
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => dot (p j) y) Finset.univ_nonempty
      exact ⟨i,h i,fun j => hi j (Finset.mem_univ _)⟩
    · rintro ⟨i,hi,h⟩ j
      exact (h j).trans hi
  have ms (i : ι) : MeasurableSet (sector p i) := by
    have c (j : ι) : Continuous (fun y => dot (p j) y) := by unfold dot; fun_prop
    simp only [sector, ofPred_and, ofPred_forall]
    exact ((isClosed_le (c i) continuous_const).inter
      (isClosed_iInter fun j => isClosed_le (c j) (c i))).measurableSet
  rw [eq,measure_iUnion₀ _ (fun i => (ms i).nullMeasurableSet),tsum_fintype]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sector_eq i _ _ (hw i) (hl i) (hr i) (hL i) (hR i) (hc i),
      tri_vol, abs_of_pos (hw i)]
  · intro i j hij
    apply measure_mono_null _ (tie_null (p i) (p j) (inj.ne hij))
    intro y h
    exact le_antisymm (h.2.2 i) (h.1.2 j)

/-- The edge data are stated before translation or normalization. -/
structure Fan (ι : Type) where
  p : ι → Plane
  u : ι → Plane
  prev : ι → ι
  next : ι → ι
  inj : Function.Injective p
  rot : ∀ i y, wedge y (u i) = dot (p i) y - dot (p (next i)) y
  ends : ∀ i, next (prev i) = i
  face : ∀ i, dot (p (next i)) (u i) = dot (p i) (u i)
  support : ∀ i j, dot (p j) (u i) ≤ dot (p i) (u i)
  pos : ∀ i, 0 < wedge (u (prev i)) (u i)

namespace Fan
variable (F : Fan ι)
def slack (i : ι) (z : Plane) := dot (F.p i) (F.u i) - dot z (F.u i)
def normal (i : ι) (z : Plane) := (F.slack i z)⁻¹ • F.u i

omit [Fintype ι] [Nonempty ι] in
lemma dot_sub (a b c : Plane) : dot (a-b) c = dot a c - dot b c := by
  simp [dot]; ring

omit [Fintype ι] [Nonempty ι] in
lemma dir (i : ι) (y : Plane) (hy : ∀ j, dot (F.p j) y ≤ dot (F.p i) y) :
    0 ≤ wedge (F.u (F.prev i)) y ∧ 0 ≤ wedge y (F.u i) := by
  rw [show wedge (F.u (F.prev i)) y = -wedge y (F.u (F.prev i)) by unfold wedge; ring,
    F.rot, F.ends, F.rot]
  exact ⟨neg_nonneg.mpr (sub_nonpos.mpr (hy _)),sub_nonneg.mpr (hy _)⟩

omit [Fintype ι] [Nonempty ι] in
lemma normal_det (z : Plane) (i : ι) :
    wedge (F.normal (F.prev i) z) (F.normal i z) =
      wedge (F.u (F.prev i)) (F.u i) / (F.slack (F.prev i) z * F.slack i z) := by
  simp only [normal,wedge,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem volume_polar (z : Plane) (h : ∀ i, 0 < F.slack i z) :
    volume (polar (fun i => F.p i - z)) =
      ∑ i, ENNReal.ofReal (wedge (F.u (F.prev i)) (F.u i) /
        (F.slack (F.prev i) z * F.slack i z) / 2) := by
  have sup (i j : ι) : dot (F.p j - z) (F.normal i z) ≤ 1 := by
    rw [normal,dot_smul,dot_sub,inv_mul_le_iff₀ (h i),mul_one,slack]
    linarith only [F.support i j]
  simp_rw [← F.normal_det]
  apply polar_vol
  · exact fun i j hij => F.inj (sub_left_inj.mp hij)
  · intro i
    rw [F.normal_det]
    exact div_pos (F.pos i) (mul_pos (h _) (h _))
  · intro i
    have eq := F.face (F.prev i)
    rw [F.ends] at eq
    rw [normal,dot_smul,dot_sub,eq]
    exact inv_mul_cancel₀ (h _).ne'
  · intro i
    rw [normal,dot_smul,dot_sub]
    exact inv_mul_cancel₀ (h _).ne'
  · exact fun i => sup _
  · exact sup
  · intro i y hy
    simp only [dot_sub,sub_le_sub_iff_right] at hy
    obtain ⟨hl,hr⟩ := F.dir i y hy
    constructor
    · convert mul_nonneg (inv_nonneg.mpr (h (F.prev i)).le) hl using 1
      simp [normal,wedge]; ring
    · convert mul_nonneg (inv_nonneg.mpr (h i).le) hr using 1
      simp [normal,wedge]; ring

def body := convexHull ℝ (Set.range F.p)

def translatedPolar (z : Plane) := {y | ∀ v ∈ F.body, dot (v-z) y ≤ 1}

omit [Fintype ι] [Nonempty ι] in
lemma bounded_on_body {y : Plane} {c : ℝ} (h : ∀ i, dot (F.p i) y ≤ c) :
    ∀ v ∈ F.body, dot v y ≤ c := by
  have cv : Convex ℝ {v | dot v y ≤ c} := by
    apply convex_halfSpace_le
    constructor
    · intro x z; simp [dot]; ring
    · intro r x; simp [dot]; ring
  exact fun _ hv => convexHull_min (by rintro _ ⟨i,rfl⟩; exact h i) cv hv

omit [Fintype ι] [Nonempty ι] in
lemma polar_eq (z : Plane) : F.translatedPolar z = polar (fun i => F.p i-z) := by
  ext y
  constructor
  · exact fun h i => h _ (subset_convexHull ℝ _ (mem_range_self i))
  · intro h v hv
    rw [dot_sub,sub_le_iff_le_add]
    apply F.bounded_on_body _ v hv
    intro i
    have e := h i
    rw [dot_sub] at e
    linarith

lemma mem_body_iff (z : Plane) : z ∈ F.body ↔ ∀ i, 0 ≤ F.slack i z := by
  constructor
  · exact fun h i => sub_nonneg.mpr (F.bounded_on_body (F.support i) z h)
  intro h
  by_contra nh
  obtain ⟨f,t,ht,htz⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((finite_range F.p).isClosed_convexHull ℝ) nh
  let y : Plane := ![f ![1,0], f ![0,1]]
  have repr (v : Plane) : f v = dot v y := by
    have hw : v = v 0 • (![1,0] : Plane) + v 1 • (![0,1] : Plane) := by
      apply plane_ext <;> simp
    calc
      _ = f (v 0 • (![1,0] : Plane) + v 1 • (![0,1] : Plane)) := congrArg f hw
      _ = _ := by rw [map_add,map_smul,map_smul]; rfl
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => dot (F.p j) y) Finset.univ_nonempty
  have he := ht _ (subset_convexHull ℝ _ (mem_range_self i))
  rw [repr] at he htz
  obtain ⟨hl,hr⟩ := F.dir i y (fun j => hi j (Finset.mem_univ j))
  have le : dot z y ≤ dot (F.p i) y := by
    rw [coords (F.pos i) y]
    simp only [dot_add,dot_smul]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (div_nonneg hr (F.pos i).le)
      have e := F.face (F.prev i)
      rw [F.ends] at e
      rw [e]
      exact sub_nonneg.mp (h _)
    · exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (h _)) (div_nonneg hl (F.pos i).le)
  exact (not_lt.mpr le) (he.trans htz)

theorem interior_iff (z : Plane) : z ∈ interior F.body ↔ ∀ i, 0 < F.slack i z := by
  constructor
  · intro hz i
    have cont : Continuous (fun t : ℝ => z + t • F.u i) := by fun_prop
    have nh : {t : ℝ | z + t • F.u i ∈ F.body} ∈ nhds (0 : ℝ) :=
      cont.continuousAt (show F.body ∈ nhds (z + (0:ℝ) • F.u i) by
        simpa using mem_interior_iff_mem_nhds.mp hz)
    obtain ⟨a,b,⟨ha,hb⟩,hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp nh
    obtain ⟨t,ht,htb⟩ := exists_between hb
    have hs := (F.mem_body_iff _).mp (hab ⟨ha.trans ht,htb⟩) i
    have pos : 0 < dot (F.u i) (F.u i) := by
      have w := F.pos i
      unfold dot
      unfold wedge at w
      by_cases h0 : F.u i 0 = 0
      · have h1 : F.u i 1 ≠ 0 := by intro h; rw [h,h0] at w; simp at w
        nlinarith [sq_pos_of_ne_zero h1]
      · nlinarith [sq_pos_of_ne_zero h0,sq_nonneg (F.u i 1)]
    unfold slack at hs ⊢
    rw [show dot (z + t • F.u i) (F.u i) = dot z (F.u i) + t * dot (F.u i) (F.u i) by
      simp [dot]; ring] at hs
    linarith only [hs,mul_pos ht pos]
  · intro h
    let S := {v | ∀ i, 0 < F.slack i v}
    have ho : IsOpen S := by
      simp only [S,ofPred_forall]
      apply isOpen_iInter_of_finite
      intro i
      exact isOpen_lt continuous_const (show Continuous (fun v => F.slack i v) by
        unfold slack dot; fun_prop)
    exact interior_maximal (show S ⊆ F.body from fun v hv =>
      (F.mem_body_iff v).mpr (fun i => (hv i).le)) ho h

def polarArea (z : Plane) := (volume (F.translatedPolar z)).toReal

theorem area_formula (z : Plane) (h : z ∈ interior F.body) :
    F.polarArea z = ∑ i, wedge (F.u (F.prev i)) (F.u i) /
        (F.slack (F.prev i) z * F.slack i z) / 2 := by
  have hp := (F.interior_iff z).mp h
  unfold polarArea
  rw [F.polar_eq,F.volume_polar z hp,ENNReal.toReal_sum (by intros; exact ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal
    (by have := F.pos i; have := hp i; have := hp (F.prev i); positivity)

end Fan

end
end PolarVolumes.Area
