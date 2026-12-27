import Results.PlusQData
import Results.PentagonExact
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace PolarVolumes.Plus.Quadratic
open PolarVolumes.PentagonExact (pair_bound correction)
open Filter Topology

set_option maxHeartbeats 2000000

def a : ℝ := -4 + Real.sqrt 13
def x : ℝ := a / 3
def value : ℝ := (46 + 13 * Real.sqrt 13) / 324
def center : Area.Plane := ![x,0]

theorem root :
    a ∈ Set.Ioo (-1) 0 ∧ a^2 + 8*a + 3 = 0 ∧
    ∀ b : ℝ, -3 < b → b^2 + 8*b + 3 = 0 → b = a := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)
  have h : a ∈ Set.Ioo (-1) 0 := by
    unfold a
    constructor <;> nlinarith [Real.sqrt_nonneg 13]
  have he : a^2 + 8*a + 3 = 0 := by
    unfold a
    linarith
  refine ⟨h,he,?_⟩
  intro b hb eq
  have hf : (b-a)*(b+a+8) = 0 := by linear_combination eq - he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by linarith [h.1]))

theorem coordinates : 0 < 1+x ∧ 0 < 1-x ∧ 3*x^2 + 8*x + 1 = 0 := by
  obtain ⟨⟨hl,hr⟩,he,_⟩ := root
  unfold x
  refine ⟨by linarith,by linarith,?_⟩
  linear_combination he / 3

theorem feasible : slacksPositive x 0 := by
  intro i
  fin_cases i <;> norm_num [slacks] <;> linarith [coordinates.1,coordinates.2.1]

theorem area_value : 2*rationalArea x 0/27 = value := by
  obtain ⟨hp,hm,he⟩ := coordinates
  have hf : rationalArea x 0 = 2*(x+2)/((1+x)*(1-x))^2 := by
    norm_num [rationalArea,slacks]
    field_simp
    ring
  have hv : value = (98+39*x)/324 := by unfold value x a; ring
  rw [hf,hv]
  have id : (98+39*x)*((1+x)*(1-x))^2 - 48*(x+2) = 0 := by
    linear_combination (13*x^3-2*x^2-25*x+2)*he
  field_simp
  linarith only [id]

/-- The sum of the four first-order corrections vanishes in every direction. -/
theorem linear_zero (u v : ℝ) :
    correction 1 (1+x) (1+x) (u-v) u +
    correction 2 (1+x) (1-x) u (-u+2*v) +
    correction 3 (1-x) (1-x) (-u+2*v) (-u-v) +
    correction 2 (1-x) (1+x) (-u-v) (u-v) = 0 := by
  obtain ⟨hp,hm,he⟩ := coordinates
  unfold correction
  have id : (1-x)^3 - 3*(1+x)^3 + 2*(1+x)*(1-x)*((1-x)-(1+x)) = 0 := by
    linear_combination -2*he
  field_simp
  linear_combination (2*u-v)*id

theorem optimal (X Y : ℝ) (h : slacksPositive X Y) :
    rationalArea x 0 ≤ rationalArea X Y ∧
    (rationalArea x 0 = rationalArea X Y → X = x ∧ Y = 0) := by
  obtain ⟨hp,hm,_⟩ := coordinates
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  change 0 < 1+X at h0
  change 0 < 1-X+2*Y at h1
  change 0 < 1-X-Y at h2
  change 0 < 1+X-Y at h3
  let u := X-x
  have e0 : 1+X = 1+x+u := by unfold u; ring
  have e1 : 1-X+2*Y = 1-x+(-u+2*Y) := by unfold u; ring
  have e2 : 1-X-Y = 1-x+(-u-Y) := by unfold u; ring
  have e3 : 1+X-Y = 1+x+(u-Y) := by unfold u; ring
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have k0 := pair_bound hp hp h3 h0 (by norm_num : (0:ℝ)<1)
  have k1 := (pair_bound hp hm h0 h1 (by norm_num : (0:ℝ)<2)).1
  have k2 := (pair_bound hm hm h1 h2 (by norm_num : (0:ℝ)<3)).1
  have k3 := (pair_bound hm hp h2 h3 (by norm_num : (0:ℝ)<2)).1
  have e := linear_zero u Y
  norm_num [rationalArea,slacks] at k0 ⊢
  rw [e3,e2,e1,e0]
  constructor
  · linarith only [k0.1,k1,k2,k3,e]
  · intro H
    obtain ⟨hv,hu⟩ := k0.2 (by linarith only [k0.1,k1,k2,k3,e,H])
    exact ⟨sub_eq_zero.mp hu, by linarith only [hv,hu]⟩

theorem stationary :
    HasDerivAt (fun t => rationalArea t 0) 0 x ∧
    HasDerivAt (fun t => rationalArea x t) 0 0 := by
  obtain ⟨hp,hm,_⟩ := coordinates
  have lx : IsLocalMin (fun t => rationalArea t 0) x := by
    filter_upwards [Ioo_mem_nhds (show -1 < x by linarith) (show x < 1 by linarith)] with t ht
    obtain ⟨hl,hr⟩ := ht
    apply (optimal t 0 _).1
    intro i
    fin_cases i <;> norm_num [slacks] <;> linarith
  have ly : IsLocalMin (fun t => rationalArea x t) 0 := by
    filter_upwards [Ioo_mem_nhds (show (x-1)/2 < 0 by linarith) hp, Iio_mem_nhds hm] with t ht ht'
    obtain ⟨hl,hr⟩ := ht
    change t < 1-x at ht'
    apply (optimal x t _).1
    intro i
    fin_cases i <;> norm_num [slacks] <;> linarith
  have dx : DifferentiableAt ℝ (fun t => rationalArea t 0) x := by
    norm_num [rationalArea,slacks]
    fun_prop (disch := simp only [ne_eq,mul_eq_zero,not_or]; repeat' first | constructor | linarith)
  have dy : DifferentiableAt ℝ (fun t => rationalArea x t) 0 := by
    norm_num [rationalArea,slacks]
    fun_prop (disch := simp only [ne_eq,mul_eq_zero,not_or]; repeat' first | constructor | linarith)
  have dx' := dx.hasDerivAt
  have dy' := dy.hasDerivAt
  rw [lx.deriv_eq_zero] at dx'
  rw [ly.deriv_eq_zero] at dy'
  exact ⟨dx',dy'⟩

theorem stationaryPoint :
    a ∈ Set.Ioo (-1) 0 ∧ a^2 + 8*a + 3 = 0 ∧
    (∀ b : ℝ, -3 < b → b^2 + 8*b + 3 = 0 → b = a) ∧
    slacksPositive x 0 ∧
    (∀ i j, 0 < slacks x 0 i * slacks x 0 j) ∧
    HasDerivAt (fun t => rationalArea t 0) 0 x ∧
    HasDerivAt (fun t => rationalArea x t) 0 0 ∧
    2*rationalArea x 0/27 = (46+13*Real.sqrt 13)/324 ∧
    2*rationalArea x 0/27 - (43+13*Real.sqrt 13)/324 = 1/108 := by
  refine ⟨root.1,root.2.1,root.2.2,feasible,fun i j => mul_pos (feasible i) (feasible j),
    stationary.1,stationary.2,area_value,?_⟩
  rw [area_value]
  unfold value
  ring

#print axioms stationaryPoint
end PolarVolumes.Plus.Quadratic
