import Results.FanBoundary
import Results.FanExtreme
import Results.HexagonFan
import Results.PentagonExact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace PolarVolumes.HexagonExact
open Polynomial IntermediateField

def cubic (a b c : ℤ) : ℤ[X] := X^3 - C a * X^2 - C b * X - C c

theorem cubicDegree (a b c p : ℤ) (hp : Prime p) (ha : p ∣ a) (hb : p ∣ b)
    (hc : p ∣ c) (hcc : ¬ p^2 ∣ c) (t : ℝ)
    (ht : t^3 - a*t^2 - b*t - c = 0) :
    IsIntegral ℚ t ∧ Module.finrank ℚ ℚ⟮t⟯ = 3 := by
  let f := cubic a b c
  have hd : f.natDegree = 3 := by unfold f cubic; compute_degree!
  have hm : f.Monic := by
    show f.coeff f.natDegree = 1
    rw [hd]
    simp only [f,cubic,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X]; norm_num
  have hi : Irreducible f := by
    apply irreducible_of_eisenstein_criterion ((Ideal.span_singleton_prime hp.ne_zero).mpr hp)
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
      exact hp.not_isUnit ∘ isUnit_of_dvd_one
    · intro n hn
      rw [coe_lt_degree, hd] at hn
      rw [Ideal.mem_span_singleton]
      interval_cases n <;> simp only [f,cubic,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X] <;> simp [ha,hb,hc]
    · rw [← natDegree_pos_iff_degree_pos, hd]; decide
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      simp only [f,cubic,coeff_sub,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X]; simpa using hcc
    · exact hm.isPrimitive
  let g := f.map (Int.castRingHom ℚ)
  have hm' : g.Monic := hm.map _
  have hi' : Irreducible g :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hi
  have hz : aeval t g = 0 := by
    simpa [g,f,cubic] using ht
  have hInt : IsIntegral ℚ t := ⟨g,hm',hz⟩
  refine ⟨hInt,?_⟩
  rw [IntermediateField.adjoin.finrank hInt, ← minpoly.eq_of_irreducible_of_monic hi' hz hm']
  exact (hm.natDegree_map _).trans hd

def poly (t : ℝ) := 2*t^3 - 6*t^2 + 1
def value (t : ℝ) := (20 + 52*t - 20*t^2)/18

theorem rootDegree (t : ℝ) (ht : poly t = 0) :
    Module.finrank ℚ ℚ⟮t⟯ = 3 := by
  have h := cubicDegree 0 12 12 3 (by exact Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 3)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (2*t-2) (by
      norm_num
      unfold poly at ht
      linear_combination 4 * ht)
  have he : ℚ⟮2*t-2⟯ = ℚ⟮t⟯ := by
    rw [show 2*t-2 = t*algebraMap ℚ ℝ 2 + algebraMap ℚ ℝ (-2) by norm_num; ring,
      adjoin_simple_add_algebraMap, adjoin_simple_mul_algebraMap _ _ (by norm_num)]
  rw [← he]
  exact h.2

theorem valueDegree (t : ℝ) (ht : poly t = 0) :
    Module.finrank ℚ ℚ⟮value t⟯ = 3 := by
  have h := cubicDegree 18 30 2 2 (by exact Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 2)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (9*value t) (by
      norm_num
      unfold poly at ht
      unfold value
      linear_combination (-500*t^3 + 2400*t^2 - 2340*t - 1102) * ht)
  have he : ℚ⟮9*value t⟯ = ℚ⟮value t⟯ := by
    rw [show 9*value t = value t * algebraMap ℚ ℝ 9 by norm_num; ring,
      adjoin_simple_mul_algebraMap _ _ (by norm_num)]
  rw [← he]
  exact h.2

theorem valueField (t : ℝ) (ht : poly t = 0) : ℚ⟮value t⟯ = ℚ⟮t⟯ := by
  have : FiniteDimensional ℚ ℚ⟮t⟯ := Module.finite_of_finrank_pos (by rw [rootDegree t ht]; decide)
  apply IntermediateField.eq_of_le_of_finrank_eq
  · rw [adjoin_simple_le_iff]
    have h := mem_adjoin_simple_self ℚ t
    unfold value
    exact div_mem (sub_mem (add_mem (by simp) (mul_mem (by simp) h))
      (mul_mem (by simp) (pow_mem h _))) (by simp)
  · rw [valueDegree t ht,rootDegree t ht]

theorem realRoot :
    ∃! t : ℝ, t ∈ Set.Ioo 0 1 ∧ poly t = 0 := by
  have h : Continuous poly := by unfold poly; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1)
    h.continuousOn (show (0:ℝ) ∈ Set.Ioo (poly 1) (poly 0) from
      ⟨by norm_num [poly], by norm_num [poly]⟩)
  refine ⟨t,⟨ht,he⟩,?_⟩
  rintro u ⟨⟨hu,hu'⟩,hoe⟩
  obtain ⟨ht,ht'⟩ := ht
  have hv : 0 < 3*u+3*t - (u^2 + u*t + t^2) := by nlinarith
  have hf : (u-t)*(3*u+3*t-(u^2+u*t+t^2)) = 0 := by
    unfold poly at he hoe
    linear_combination (he - hoe)/2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hv.ne')

def interiorSlacks (x y : ℝ) : Prop := 0 < 2+x-y ∧ 0 < x ∧ 0 < x+y-1 ∧
  0 < y ∧ 0 < 2-x ∧ 0 < 5-2*x-y

def halfSum (a b c d e f : ℝ) := (3/(f*a)+1/(a*b)+1/(b*c)+1/(c*d)+1/(d*e)+1/(e*f))/2

def rationalArea (x y : ℝ) := halfSum (2+x-y) x (x+y-1) y (2-x) (5-2*x-y)

theorem areaIdentity (t : ℝ) (ht : poly t = 0) (ht₀ : 0 < t) (ht₁ : t < 1) :
    rationalArea 1 (3*t) = value t := by
  have ha : 0 < 3-3*t := by linarith
  have hb : 0 < t*(1-t) := by nlinarith
  have he : rationalArea 1 (3*t) - value t =
      poly t * (10*t^3 - 16*t^2 + 4*t + 1) / (18*t^2*(1-t)^2) := by
    unfold rationalArea halfSum value poly
    rw [show (2:ℝ)+1-3*t = 3-3*t by ring, show 1+3*t-1 = 3*t by ring,
      show (2:ℝ)-1 = 1 by ring, show (5:ℝ)-2*1-3*t = 3-3*t by ring]
    have : 0 < 1-t := by linarith
    field_simp
    ring
  rw [ht,zero_mul,zero_div] at he
  exact sub_eq_zero.mp he

theorem criticalCoefficients (t : ℝ) (ht : poly t = 0) (ht₀ : 0 < t) (ht₁ : t < 1) :
    3 / (3-3*t)^3 + 1 / (3-3*t)^2 - 1 / (3*t)^2 - 1 / (3*t)^3 = 0 := by
  have ha : 0 < 3-3*t := by linarith
  have : 0 < 1-t := by linarith
  have eq : 3 / (3-3*t)^3 + 1 / (3-3*t)^2 - 1 / (3*t)^2 - 1 / (3*t)^3 =
      -poly t / (27*t^3*(1-t)^3) := by
    unfold poly
    field_simp
    ring
  rw [eq,ht,neg_zero,zero_div]

open PolarVolumes.PentagonExact in
theorem wedgeMinimum (a c u v : ℝ) (ha : 0 < a) (hc : 0 < c)
    (he : 3 / a^3 + 1 / a^2 - 1 / c^2 - 1 / c^3 = 0)
    (h₀ : 0 < a+(u-v)) (h₁ : 0 < 1+u) (h₂ : 0 < c+(u+v))
    (h₃ : 0 < c+v) (h₄ : 0 < 1+ -u) (h₅ : 0 < a+(-2*u-v)) :
    let z := halfSum (a+(u-v)) (1+u) (c+(u+v)) (c+v) (1+ -u) (a+(-2*u-v))
    halfSum a 1 c c 1 a ≤ z ∧ (halfSum a 1 c c 1 a = z → u = 0 ∧ v = 0) := by
  have h1 : (0:ℝ) < 1 := by norm_num
  obtain ⟨l₀,_⟩ := pair_bound ha ha h₅ h₀ (by norm_num : (0:ℝ) < 3)
  obtain ⟨l₁,_⟩ := pair_bound ha h1 h₀ h₁ h1
  obtain ⟨l₂,_⟩ := pair_bound h1 hc h₁ h₂ h1
  obtain ⟨l₃,eq⟩ := pair_bound hc hc h₂ h₃ h1
  obtain ⟨l₄,_⟩ := pair_bound hc h1 h₃ h₄ h1
  obtain ⟨l₅,_⟩ := pair_bound h1 ha h₄ h₅ h1
  have hs : correction 3 a a (-2*u-v) (u-v) + correction 1 a 1 (u-v) u +
      correction 1 1 c u (u+v) + correction 1 c c (u+v) v +
      correction 1 c 1 v (-u) + correction 1 1 a (-u) (-2*u-v) = 0 := by
    calc
      _ = -(u+2*v) * (3/a^3 + 1/a^2 - 1/c^2 - 1/c^3) := by
        unfold correction
        field_simp
        ring
      _ = 0 := by rw [he,mul_zero]
  dsimp only [halfSum]
  constructor
  · linarith only [l₀,l₁,l₂,l₃,l₄,l₅,hs]
  · intro hn
    obtain ⟨hu,hv⟩ := eq (by linarith only [l₀,l₁,l₂,l₃,l₄,l₅,hs,hn])
    exact ⟨by linarith, hv⟩

theorem minimumOnSlacks (t : ℝ) (ht : poly t = 0) (ht₀ : 0 < t) (ht₁ : t < 1) :
    interiorSlacks 1 (3*t) ∧ rationalArea 1 (3*t) = value t ∧
    ∀ x y, interiorSlacks x y → value t ≤ rationalArea x y ∧
      (value t = rationalArea x y ↔ x = 1 ∧ y = 3*t) := by
  have id := areaIdentity t ht ht₀ ht₁
  refine ⟨?_, id, ?_⟩
  · unfold interiorSlacks
    exact ⟨by linarith,by norm_num,by linarith,by linarith,by norm_num,by linarith⟩
  rintro x y ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩
  have h := wedgeMinimum (3-3*t) (3*t) (x-1) (y-3*t) (by linarith) (by linarith)
    (criticalCoefficients _ ht ht₀ ht₁) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hbase : halfSum (3-3*t) 1 (3*t) (3*t) 1 (3-3*t) = value t := by
    rw [← id]; unfold rationalArea; congr 1 <;> ring
  have hpoint : halfSum (3-3*t+(x-1-(y-3*t))) (1+(x-1)) (3*t+(x-1+(y-3*t)))
      (3*t+(y-3*t)) (1+ -(x-1)) (3-3*t+(-2*(x-1)-(y-3*t))) = rationalArea x y := by
    unfold rationalArea; congr 1 <;> ring
  dsimp only at h
  rw [hbase,hpoint] at h
  refine ⟨h.1,fun hxy => ?_,?_⟩
  · exact ⟨sub_eq_zero.mp (h.2 hxy).1, sub_eq_zero.mp (h.2 hxy).2⟩
  · rintro ⟨rfl,rfl⟩; exact id.symm

theorem fullRationalCertificate :
    ∃ t : ℝ, t ∈ Set.Ioo 0 1 ∧ poly t = 0 ∧ interiorSlacks 1 (3*t) ∧
      rationalArea 1 (3*t) = value t ∧ Module.finrank ℚ ℚ⟮value t⟯ = 3 ∧
      ℚ⟮value t⟯ = ℚ⟮t⟯ ∧
      ∀ x y, interiorSlacks x y → value t ≤ rationalArea x y ∧
        (value t = rationalArea x y ↔ x = 1 ∧ y = 3*t) := by
  obtain ⟨t, ⟨hi,ht⟩, _⟩ := realRoot
  obtain ⟨h,j,k⟩ := minimumOnSlacks t ht hi.1 hi.2
  exact ⟨t,hi,ht,h,j,valueDegree t ht,valueField t ht,k⟩

open Filter Topology

theorem stationary (t : ℝ) (ht : poly t = 0) (ht₀ : 0 < t) (ht₁ : t < 1) :
    HasDerivAt (fun x => rationalArea x (3*t)) 0 1 ∧
    HasDerivAt (fun y => rationalArea 1 y) 0 (3*t) := by
  obtain ⟨_,id,h⟩ := minimumOnSlacks t ht ht₀ ht₁
  have lx : IsLocalMin (fun x => rationalArea x (3*t)) 1 := by
    filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num), Ioi_mem_nhds (show 1-3*t < 1 by linarith),
        Ioi_mem_nhds (show 3*t-2 < 1 by linarith),
        Iio_mem_nhds (show (1:ℝ) < 2 by norm_num),
        Iio_mem_nhds (show (1:ℝ) < (5-3*t)/2 by linarith)] with x hx hy hz hu hv
    simp only [Set.mem_Ioi,Set.mem_Iio] at hx hy hz hu hv
    rw [id]
    exact (h x (3*t) ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩).1
  have ly : IsLocalMin (fun y => rationalArea 1 y) (3*t) := by
    filter_upwards [Ioo_mem_nhds (show (0:ℝ) < 3*t by linarith)
        (show 3*t < 3 by linarith)] with y hy
    obtain ⟨hu,hv⟩ := hy
    rw [id]
    exact (h 1 y ⟨by linarith,by norm_num,by linarith,hu,by norm_num,by linarith⟩).1
  have dx : DifferentiableAt ℝ (fun x => rationalArea x (3*t)) 1 := by
    unfold rationalArea halfSum
    fun_prop (disch := simp only [ne_eq,mul_eq_zero,not_or]; repeat' first | constructor | linarith)
  have dy : DifferentiableAt ℝ (fun y => rationalArea 1 y) (3*t) := by
    unfold rationalArea halfSum
    fun_prop (disch := simp only [ne_eq,mul_eq_zero,not_or]; repeat' first | constructor | linarith)
  exact ⟨lx.deriv_eq_zero ▸ dx.hasDerivAt, ly.deriv_eq_zero ▸ dy.hasDerivAt⟩

def isolator := Set.Ioo (442125301668475412/1000000000000000000 : ℝ)
  (442125301668475413/1000000000000000000)

theorem stationaryPoint :
    ∃! t : ℝ, t ∈ Set.Ioo 0 1 ∧ t ∈ isolator ∧ poly t = 0 ∧
      interiorSlacks 1 (3*t) ∧ rationalArea 1 (3*t) = value t ∧
      HasDerivAt (fun x => rationalArea x (3*t)) 0 1 ∧
      HasDerivAt (fun y => rationalArea 1 y) 0 (3*t) := by
  have h : Continuous poly := by unfold poly; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo'
    (by norm_num : (442125301668475412:ℝ)/1000000000000000000 ≤ 442125301668475413/1000000000000000000)
    h.continuousOn (show (0:ℝ) ∈ Set.Ioo (poly (442125301668475413/1000000000000000000)) (poly (442125301668475412/1000000000000000000)) from ⟨by norm_num [poly], by norm_num [poly]⟩)
  have ht₀ : 0 < t := by linarith [ht.1]
  have ht₁ : t < 1 := by linarith [ht.2]
  obtain ⟨ha,hb,_⟩ := minimumOnSlacks t he ht₀ ht₁
  refine ⟨t,⟨⟨ht₀,ht₁⟩,ht,he,ha,hb,stationary t he ht₀ ht₁⟩,?_⟩
  rintro u ⟨hu,_,hv,_⟩
  exact realRoot.unique ⟨hu,hv⟩ ⟨⟨ht₀,ht₁⟩,he⟩

open PolarVolumes.Area PolarVolumes.HexagonFan

theorem interior_eq (z : Plane) :
    z ∈ interior fan.body ↔ interiorSlacks (z 0) (z 1) := by
  rw [fan.interior_iff]
  simp_rw [slack_eq]
  simp [interiorSlacks,Fin.forall_fin_succ,slacks]

theorem actual_area (z : Plane) (hz : z ∈ interior fan.body) :
    fan.polarArea z = rationalArea (z 0) (z 1) := by
  rw [fan.area_formula z hz]
  simp_rw [det_eq,slack_eq]
  change ∑ i : Fin 6, ![(3:ℝ),1,1,1,1,1] i /
    (slacks (z 0) (z 1) (predIndex i) * slacks (z 0) (z 1) i) / 2 = _
  simp [Fin.sum_univ_succ,slacks,predIndex,rationalArea,halfSum]
  ring

def lattice : Fin 6 → ℤ × ℤ := ![(1,3),(0,2),(0,1),(1,0),(2,0),(2,1)]

theorem polygonData :
    fan.body = convexHull ℝ (Set.range vertex) ∧
    fan.body.extremePoints ℝ = Set.range vertex ∧ Function.Injective vertex ∧
    (interior fan.body).Nonempty ∧
    (∀ i, fan.p i = ![((lattice i).1:ℝ),((lattice i).2:ℝ)]) ∧
    (∀ i, Int.gcd ((lattice (succIndex i)).1-(lattice i).1)
      ((lattice (succIndex i)).2-(lattice i).2) = 1) ∧
    (∀ i j, dot (fan.p j) (fan.u i) = dot (fan.p i) (fan.u i) ↔
      j = i ∨ j = succIndex i) ∧
    (∀ i, 0 < wedge (fan.u (predIndex i)) (fan.u i)) ∧
    (∀ z : Plane, z ∈ interior fan.body ↔ interiorSlacks (z 0) (z 1)) ∧
    (∀ z ∈ interior fan.body, fan.polarArea z = rationalArea (z 0) (z 1)) := by
  refine ⟨rfl,fan.extreme,fan.inj,⟨![1,1],?_⟩,?_,by decide,?_,fan.pos,interior_eq,actual_area⟩
  · rw [interior_eq]
    norm_num [interiorSlacks]
  · intro i
    fin_cases i <;> norm_num [fan,vertex,lattice]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [fan,vertex,outward,dot,succIndex]

theorem at_root (t : ℝ) (ht : poly t = 0) (hi : t ∈ Set.Ioo 0 1) :
    ![1,3*t] ∈ interior fan.body ∧ fan.polarArea ![1,3*t] = value t ∧
    ∀ z ∈ interior fan.body, value t ≤ fan.polarArea z ∧
      (value t = fan.polarArea z ↔ z = ![1,3*t]) := by
  obtain ⟨hs,hv,hmin⟩ := minimumOnSlacks t ht hi.1 hi.2
  have hi' : ![1,3*t] ∈ interior fan.body := (interior_eq _).mpr hs
  refine ⟨hi',(actual_area _ hi').trans hv,?_⟩
  intro z hz
  rw [actual_area _ hz]
  obtain ⟨h,h'⟩ := hmin _ _ ((interior_eq _).mp hz)
  exact ⟨h,h'.trans ⟨fun hh => plane_ext hh.1 hh.2, fun hh => by rw [hh]; exact ⟨rfl,rfl⟩⟩⟩

theorem minimumDegree :
    ∃ z ∈ interior fan.body, (∀ w ∈ interior fan.body, fan.polarArea z ≤ fan.polarArea w) ∧
      IsIntegral ℚ (fan.polarArea z) ∧ Module.finrank ℚ ℚ⟮fan.polarArea z⟯ = 3 ∧
      adjoin ℚ ({z 0,z 1} : Set ℝ) = ℚ⟮fan.polarArea z⟯ := by
  obtain ⟨t,⟨hi,ht⟩,_⟩ := realRoot
  obtain ⟨hz,hv,hm⟩ := at_root t ht hi
  refine ⟨![1,3*t],hz,?_⟩
  rw [hv]
  have he : ℚ⟮3*t⟯ = ℚ⟮t⟯ := by
    rw [show 3*t = t*algebraMap ℚ ℝ 3 by norm_num; ring,
      adjoin_simple_mul_algebraMap _ _ (by norm_num)]
  refine ⟨fun w hw => (hm w hw).1,?_,valueDegree t ht,?_⟩
  · have : FiniteDimensional ℚ ℚ⟮value t⟯ := Module.finite_of_finrank_pos (by
      rw [valueDegree t ht]; decide)
    let v : ℚ⟮value t⟯ := ⟨value t,mem_adjoin_simple_self _ _⟩
    exact (IntermediateField.isIntegral_iff (x := v)).mp (Algebra.IsIntegral.isIntegral v)
  · rw [valueField t ht,← he]
    apply le_antisymm
    · rw [adjoin_le_iff]
      exact Set.insert_subset (one_mem _) (Set.singleton_subset_iff.mpr
        (mem_adjoin_simple_self ℚ (3*t)))
    · rw [adjoin_simple_le_iff]
      exact subset_adjoin ℚ _ (by simp)

theorem polarMinimum :
    (∃ t : ℝ, t ∈ Set.Ioo 0 1 ∧ t ∈ isolator ∧ poly t = 0 ∧
      ![1,3*t] ∈ interior fan.body ∧ fan.polarArea ![1,3*t] = value t ∧
      ∀ z ∈ interior fan.body, value t ≤ fan.polarArea z ∧
        (value t = fan.polarArea z ↔ z = ![1,3*t])) ∧
    (∀ w ∈ frontier fan.body, Filter.Tendsto fan.polarArea
      (nhdsWithin w (interior fan.body)) Filter.atTop) := by
  obtain ⟨t,⟨hi,hb,he,_⟩,_⟩ := stationaryPoint
  exact ⟨⟨t,hi,hb,he,at_root t he hi⟩,fan.boundary⟩

end PolarVolumes.HexagonExact
