import Wach.Chamber
import Mathlib.Tactic.FunProp

noncomputable section
namespace Wach.Chamber
open Table
namespace MatrixChart

abbrev Input := Cells ℝ × Cells ℝ × ℝ × ℝ
variable (T : Input)

def m := T.1
def n := T.2.1
def r := T.2.2.1
def s := T.2.2.2
def minor (i j : Fin 4) := m T i * n T j - n T i * m T j
def off (i : Fin 4) := n T i / m T i - s T / r T
def a := -off T 0
def b := off T 1
def c := -off T 2
def d := off T 3
def Q := polygon (a T) (b T) (c T) (d T)

/-- Strict positive input chart. Its six relevant minor tests reduce to two
    opposite minor tests and strict separation about the target slope. -/
def good : Prop :=
  (∀ i, 0 < m T i) ∧ (∀ i, 0 < n T i) ∧ 0 < r T ∧ 0 < s T ∧
  n T 0 * r T < s T * m T 0 ∧ s T * m T 1 < n T 1 * r T ∧
  n T 2 * r T < s T * m T 2 ∧ s T * m T 3 < n T 3 * r T ∧
  minor T 0 2 ≠ 0 ∧ minor T 1 3 ≠ 0

def sample : Input := (![1,1,1,1],![2,6,1,3],6,16)

theorem sample_good : good sample := by
  simp [good,minor,m,n,r,s,sample,Fin.forall_fin_succ]; norm_num

theorem chamber_open : IsOpen {U | good U} := by
  simp only [good,minor,m,n,r,s,Set.ofPred_and,Set.ofPred_forall]
  repeat' first | apply IsOpen.inter | apply isOpen_iInter_of_finite; intro i
  all_goals first | apply isOpen_lt <;> fun_prop | apply isOpen_ne_fun <;> fun_prop

theorem facts (h : good T) :
    0 < a T ∧ 0 < b T ∧ 0 < c T ∧ 0 < d T ∧ a T ≠ c T ∧ b T ≠ d T := by
  obtain ⟨hm,_,hr,_,h0,h1,h2,h3,h02,h13⟩ := h
  simp only [a,b,c,d,off,neg_pos,sub_neg,sub_pos,ne_eq,neg_inj,sub_left_inj]
  refine ⟨(div_lt_div_iff₀ (hm 0) hr).mpr h0,(div_lt_div_iff₀ hr (hm 1)).mpr h1,
     (div_lt_div_iff₀ (hm 2) hr).mpr h2,(div_lt_div_iff₀ hr (hm 3)).mpr h3,?_,?_⟩
  · intro he
    apply h02
    have g := (div_eq_div_iff (hm 0).ne' (hm 2).ne').mp he
    unfold minor
    linear_combination -g
  · intro he
    apply h13
    have g := (div_eq_div_iff (hm 1).ne' (hm 3).ne').mp he
    unfold minor
    linear_combination -g

theorem minor_eq (h : good T) (i j : Fin 4) :
    minor T i j = m T i * m T j * (off T j - off T i) := by
  have hi := (h.1 i).ne'
  have hj := (h.1 j).ne'
  simp only [minor,off,sub_sub_sub_cancel_right]
  field_simp

theorem off_eq : off T = ![-a T,b T,-c T,d T] := by
  funext i
  fin_cases i <;> simp [a,b,c,d]

theorem allMinors (h : good T) (i j : Fin 4) (e : i ≠ j) : minor T i j ≠ 0 := by
  obtain ⟨ha,hb,hc,hd,hac,hbd⟩ := facts T h
  rw [minor_eq T h,off_eq T]
  refine mul_ne_zero (mul_pos (h.1 i) (h.1 j)).ne' (sub_ne_zero.mpr ?_)
  fin_cases i <;> fin_cases j <;>
    first | exact (e rfl).elim | simp [hac,hbd,Ne.symm hac,Ne.symm hbd] <;> linarith

theorem rowIndependent (h : good T) (u v : ℝ)
    (e : ∀ i, u*m T i + v*n T i = 0) : u = 0 ∧ v = 0 := by
  have f := allMinors T h 0 1 (by decide)
  constructor
  · apply mul_left_cancel₀ f
    unfold minor
    linear_combination n T 1 * e 0 - n T 0 * e 1
  · apply mul_left_cancel₀ f
    unfold minor
    linear_combination m T 0 * e 1 - m T 1 * e 0

def mult (i : Fin 4) := r T / (m T i * weights (c T) (d T) i)

theorem mult_pos (h : good T) (i : Fin 4) : 0 < mult T i := by
  obtain ⟨_,_,hc,hd,_,_⟩ := facts T h
  apply div_pos h.2.2.1 (mul_pos (h.1 i) _)
  fin_cases i <;> simp [weights,add_pos hc hd]

theorem mult_m (h : good T) (i : Fin 4) :
    m T i * mult T i = r T / weights (c T) (d T) i := by
  rw [mult,← div_div]
  have hi := (h.1 i).ne'
  rw [← mul_div_assoc,mul_div_cancel₀ _ hi]

theorem mult_n (h : good T) (i : Fin 4) :
    n T i * mult T i = (s T + r T * off T i) / weights (c T) (d T) i := by
  have hm := (h.1 i).ne'
  have hr := h.2.2.1.ne'
  have en : n T i = (s T / r T + off T i) * m T i := by
    simp [off,hm]
  rw [en,mul_assoc,mult_m T h,mul_div_assoc',add_mul,div_mul_cancel₀ _ hr,mul_comm (off T i)]

theorem coeff (h : good T) (i : Fin 4) :
    |minor T (i+2) (i+3)| * mult T (i+2) * mult T (i+3) =
    r T ^ 2 / (c T + d T) * (Q T).k i := by
  obtain ⟨ha,hb,hc,hd,_,_⟩ := facts T h
  have hi := h.1 (i+2)
  have hj := h.1 (i+3)
  have hcd := (add_pos hc hd).ne'
  rw [minor_eq T h,off_eq T,abs_mul,abs_of_pos (mul_pos hi hj)]
  unfold mult
  rw [(show ∀ (x y z w u v : ℝ), 0 < x → 0 < y →
    x * y * |z| * (w / (x * u)) * (w / (y * v)) = |z| * w^2 / (u*v) from by
      intro x y z w u v hx hy
      simp only [div_eq_mul_inv,mul_inv_rev]
      calc
        _ = |z| * w^2 * (v⁻¹ * u⁻¹) * (x*x⁻¹) * (y*y⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hx.ne',mul_inv_cancel₀ hy.ne',mul_one,mul_one])
    _ _ _ _ _ _ hi hj]
  fin_cases i <;> norm_num [Q,polygon,weights,Frame.k,det]
  all_goals first | rw [abs_of_pos (by linarith)] | rw [abs_of_neg (by linarith)]
  all_goals field_simp; ring

variable {K : Type*} [Field K] (φ : ℝ →+* K)

def sectionPt (z : Pt K) : Cells K :=
  fun i => φ (mult T i) * ((Q T).map φ).slack z i
def project (x : Cells K) : Pt K :=
  (x 0 / φ (mult T 0), x 1 / φ (mult T 1))
def slice (x : Cells K) :=
  (∑ i, φ (m T i)*x i)=φ (r T) ∧ (∑ i, φ (n T i)*x i)=φ (s T)
def raw (x : Cells K) : Cells K :=
  fun i => φ |minor T (i+2) (i+3)| * x (i+2) * x (i+3)

theorem section_mem (h : good T) (z : Pt K) : slice T φ (sectionPt T φ z) := by
  obtain ⟨_,_,hc,hd,_,_⟩ := facts T h
  have hcd := φ.injective.ne (add_pos hc hd).ne'
  rw [map_add,map_zero] at hcd
  unfold slice sectionPt
  simp only [← mul_assoc,← map_mul,mult_m T h,mult_n T h,off_eq T]
  simp [Fin.sum_univ_four,Frame.map,Q,polygon,weights,Frame.slack,dot]
  constructor <;> field_simp <;> ring

theorem project_section (h : good T) (z : Pt K) :
    project T φ (sectionPt T φ z) = z := by
  have e (i : Fin 4) : φ (mult T i) ≠ 0 := by
    simpa using φ.injective.ne (mult_pos T h i).ne'
  simp [project,sectionPt,Frame.map,Q,polygon,Frame.slack,dot,e]

theorem sec_unique (h : good T) (x : Cells K) (hx : slice T φ x) :
    sectionPt T φ (project T φ x) = x := by
  let y := sectionPt T φ (project T φ x)
  obtain ⟨h1,h2⟩ := section_mem T φ h (project T φ x)
  have e (i : Fin 4) : φ (mult T i) ≠ 0 := by simpa using φ.injective.ne (mult_pos T h i).ne'
  have f : y 0 = x 0 ∧ y 1 = x 1 := by
    simp [y,sectionPt,project,Frame.map,Q,polygon,Frame.slack,dot]
    exact ⟨mul_div_cancel₀ _ (e 0),mul_div_cancel₀ _ (e 1)⟩
  have g : φ (minor T 2 3) ≠ 0 := by simpa using φ.injective.ne (allMinors T h 2 3 (by decide))
  obtain ⟨h3,h4⟩ := hx
  change (∑ i, φ (m T i) * y i) = _ at h1
  change (∑ i, φ (n T i) * y i) = _ at h2
  simp only [Fin.sum_univ_four,f.1,f.2] at h1 h2 h3 h4
  change y = x
  funext i
  fin_cases i
  · exact f.1
  · exact f.2
  · change y 2 = x 2
    apply mul_left_cancel₀ g
    simp only [minor,map_sub,map_mul]
    linear_combination φ (n T 3)*(h1-h3) - φ (m T 3)*(h2-h4)
  · change y 3 = x 3
    apply mul_left_cancel₀ g
    simp only [minor,map_sub,map_mul]
    linear_combination φ (m T 2)*(h2-h4) - φ (n T 2)*(h1-h3)

def factor := r T ^ 2 / (c T + d T)

theorem raw_eq (h : good T) (z : Pt K) (i : Fin 4) :
    raw T φ (sectionPt T φ z) i = φ (factor T) * ((Q T).map φ).Ai z i := by
  rw [Frame.fourAi,Frame.map_k]
  have hcoeff := congrArg φ (coeff T h i)
  simp only [map_mul] at hcoeff
  unfold raw sectionPt factor
  linear_combination ((Q T).map φ).slack z (i+2) * ((Q T).map φ).slack z (i+3) * hcoeff

theorem total_raw (h : good T) (z : Pt K) :
    total (raw T φ (sectionPt T φ z)) = φ (factor T) * ((Q T).map φ).A z := by
  simp [total,raw_eq T φ h,Frame.A,Finset.mul_sum]

theorem factor_ne (h : good T) : φ (factor T) ≠ 0 := by
  obtain ⟨_,_,hc,hd,_,_⟩ := facts T h
  have e : 0 < factor T := div_pos (pow_pos h.2.2.1 _) (add_pos hc hd)
  simpa using φ.injective.ne e.ne'

theorem prob_eq (h : good T) (z : Pt K) (i : Fin 4) :
    raw T φ (sectionPt T φ z) i / total (raw T φ (sectionPt T φ z)) =
      ((Q T).map φ).prob z i := by
  rw [raw_eq T φ h,total_raw T φ h,mul_div_mul_left _ _ (factor_ne T φ h)]
  rfl

theorem unit_eq (h : good T) (z : Pt K) :
    ((∀ i, sectionPt T φ z i ≠ 0) ∧ total (raw T φ (sectionPt T φ z)) ≠ 0) ↔
    ((Q T).map φ).Valid z := by
  have e (i : Fin 4) : φ (mult T i) ≠ 0 := by simpa using φ.injective.ne (mult_pos T h i).ne'
  rw [total_raw T φ h]
  simp [sectionPt,Frame.Valid,e,factor_ne T φ h]

theorem real_sign (h : good T) (z : Pt ℝ) (i : Fin 4) :
    (0 < sectionPt T (RingHom.id ℝ) z i ↔ 0 < (Q T).slack z i) ∧
    (0 ≤ sectionPt T (RingHom.id ℝ) z i ↔ 0 ≤ (Q T).slack z i) := by
  have e : (Q T).map (RingHom.id ℝ) = Q T := by simp [Frame.map]
  simp [sectionPt,e,mul_pos_iff_of_pos_left (mult_pos T h i),
     mul_nonneg_iff_of_pos_left (mult_pos T h i)]

/-- Relate the entire affine slice, its positive sector and the statistical map
    to the normalized polygon, including all complex points. -/
def Realization : Prop :=
  (∀ i j, i ≠ j → minor T i j ≠ 0) ∧
  (∀ u v : ℝ, (∀ i, u*m T i + v*n T i = 0) → u = 0 ∧ v = 0) ∧
  (∀ i, 0 < mult T i) ∧
  (∀ z i, (0 < sectionPt T (RingHom.id ℝ) z i ↔ 0 < (Q T).slack z i) ∧
          (0 ≤ sectionPt T (RingHom.id ℝ) z i ↔ 0 ≤ (Q T).slack z i)) ∧
  (∃ x, slice T (RingHom.id ℝ) x ∧ ∀ i, 0 < x i) ∧
  ∀ {K : Type} [Field K] (φ : ℝ →+* K),
    (∀ z, slice T φ (sectionPt T φ z)) ∧
    (∀ z, project T φ (sectionPt T φ z) = z) ∧
    (∀ x, slice T φ x → sectionPt T φ (project T φ x) = x) ∧
    (∀ z i, raw T φ (sectionPt T φ z) i = φ (factor T) * ((Q T).map φ).Ai z i) ∧
    (∀ z, ((∀ i, sectionPt T φ z i ≠ 0) ∧ total (raw T φ (sectionPt T φ z)) ≠ 0) ↔
      ((Q T).map φ).Valid z) ∧
    ∀ z i, raw T φ (sectionPt T φ z) i / total (raw T φ (sectionPt T φ z)) =
      ((Q T).map φ).prob z i

theorem realization (h : good T) : Realization T := by
  refine ⟨allMinors T h,rowIndependent T h,mult_pos T h,real_sign T h,?_,?_⟩
  · obtain ⟨ha,hb,hc,hd,_,_⟩ := facts T h
    obtain ⟨z,hz⟩ := (Q T).inside_exists (genuine _ _ _ _ ha hb hc hd)
    exact ⟨_,section_mem T (RingHom.id ℝ) h z,fun i => (real_sign T h z i).1.mpr (hz i)⟩
  · intro K _ φ
    exact ⟨section_mem T φ h,project_section T φ h,sec_unique T φ h,raw_eq T φ h,
      unit_eq T φ h,prob_eq T φ h⟩

end MatrixChart
end Wach.Chamber
