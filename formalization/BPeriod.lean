import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace P2B
open Real

/-- Lift a continuous one-parameter group of normal rotations to its real speed. -/
theorem rotationSpeed (f : ℝ → Circle) (hf : Continuous f) (h0 : f 0 = 1)
    (hadd : ∀ t s, f (t+s) = f t * f s) :
    ∃ c : ℝ, ∀ t, f t = Circle.exp (t*c) := by
  let F : C(ℝ, Circle) := ⟨f, hf⟩
  obtain ⟨g, ⟨g0, gl⟩, unique⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 0
      (show Circle.exp 0 = f 0 by rw [h0, Circle.exp_zero])
  have lift (t : ℝ) : Circle.exp (g t) = f t := congrFun gl t
  have add (t s : ℝ) : g (t+s) = g t + g s := by
    let G : C(ℝ, ℝ) := ⟨fun x => g (t+x) - g t, by fun_prop⟩
    have eq : G = g := by
      apply unique
      constructor
      · change g (t+0) - g t = 0
        simp
      · funext x
        change Circle.exp (g (t+x) - g t) = f x
        rw [Circle.exp_sub, lift, lift, hadd, mul_comm, mul_div_cancel_right]
    have e : g (t+s) - g t = g s := DFunLike.congr_fun eq s
    rw [add_comm (g t), ← sub_eq_iff_eq_add]
    exact e
  let L : ℝ →+ ℝ := ⟨⟨g, g0⟩, add⟩
  use g 1
  intro t
  have hg : g (t*1) = t * g 1 := map_real_smul L g.continuous t 1
  rw [mul_one] at hg
  rw [← hg, lift]


abbrev T := Fin 3 → Circle

def orbit (v : Fin 3 → ℝ) (t : ℝ) : T := fun i => Circle.exp (t * v i)

def wind (n : Fin 3 → ℤ) (t : ℝ) : T := fun i => Circle.exp (t * n i)

def Primitive (n : Fin 3 → ℤ) : Prop := ∀ d : ℤ, (∀ i, d ∣ n i) → IsUnit d

theorem primitive_of_unit_weight (n : Fin 3 → ℤ)
    (h : ∀ t, wind n t = 1 → Circle.exp t = 1) : Primitive n := by
  intro d hd
  have dz : d ≠ 0 := by
    intro e
    apply Circle.exp_pi_ne_one
    apply h
    funext i
    have hi := hd i
    rw [e, zero_dvd_iff] at hi
    simp [wind, hi]
  have dz' : (d : ℝ) ≠ 0 := by exact_mod_cast dz
  have key : wind n (2*π/d) = 1 := by
    funext i
    obtain ⟨k, hk⟩ := hd i
    change Circle.exp (2*π/d * (n i : ℝ)) = 1
    apply Circle.exp_eq_one.mpr
    use k
    rw [hk, Int.cast_mul]
    field_simp
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp (h _ key)
  have pos : 2 * π ≠ 0 := by positivity
  have e : (d:ℝ) * m = 1 := by
    apply mul_right_cancel₀ pos
    rw [one_mul, mul_assoc, ← hm, mul_div_cancel₀ _ dz']
  exact IsUnit.of_mul_eq_one m (by exact_mod_cast e)

/-- H is the full stabilizer. It need only contain one nonconstant real orbit. -/
theorem fullStabilizer (H : Subgroup T) (χ : H →* Circle)
    (hχ : Function.Injective χ) (hc : Continuous χ)
    (v : Fin 3 → ℝ) (hv : v ≠ 0) (hs : ∀ t, orbit v t ∈ H) :
    ∃ n : Fin 3 → ℤ, Primitive n ∧
      (∀ t, ∃ h : H, h.val = wind n t ∧ χ h = Circle.exp t) ∧
      (∀ h : H, ∃ t, h.val = wind n t) := by
  let a : ℝ → H := fun t => ⟨orbit v t, hs t⟩
  have a0 : a 0 = 1 := by ext i; simp [a, orbit]
  have aa (s t : ℝ) : a (s+t) = a s * a t := by
    apply Subtype.ext
    funext i
    change Circle.exp ((s+t)*v i) = Circle.exp (s*v i) * Circle.exp (t*v i)
    rw [add_mul, Circle.exp_add]
  have ca : Continuous a := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun i => Circle.exp.continuous.comp (by fun_prop)
  obtain ⟨c, speed⟩ := rotationSpeed (fun t => χ (a t)) (hc.comp ca)
    (by rw [a0, map_one]) (fun t s => by rw [aa, map_mul])
  have cz : c ≠ 0 := by
    intro z
    apply hv
    funext i
    by_contra h
    have hi : v i ≠ 0 := h
    have eq : a (π / v i) = 1 := hχ (by rw [speed, z, mul_zero, Circle.exp_zero, map_one])
    have pe : Circle.exp (π / v i * v i) = 1 :=
      congrFun (congrArg Subtype.val eq) i
    rw [div_mul_cancel₀ _ hi] at pe
    exact Circle.exp_pi_ne_one pe
  have speed' (t : ℝ) : χ (a (t/c)) = Circle.exp t := by rw [speed, div_mul_cancel₀ _ cz]
  have per : a (2*π/c) = 1 := hχ (by rw [speed', Circle.exp_two_pi, map_one])
  have coord (i) : ∃ n : ℤ, 2*π/c * v i = n*(2*π) :=
    Circle.exp_eq_one.mp (congrFun (congrArg Subtype.val per) i)
  choose n hn using coord
  have val (t : ℝ) : (a (t/c)).val = wind n t := by
    funext i
    change Circle.exp (t/c * v i) = Circle.exp (t * n i)
    congr 1
    have e : v i / c = n i := by
      apply mul_right_cancel₀ (show 2 * π ≠ 0 by positivity)
      rw [← hn]
      ring
    rw [← e]
    ring
  refine ⟨n, primitive_of_unit_weight n ?_, fun t => ⟨_, val t, speed' t⟩, ?_⟩
  · intro t ht
    have e : a (t/c) = 1 := Subtype.ext ((val t).trans ht)
    rw [← speed', e, map_one]
  · intro h
    obtain ⟨t, ht⟩ := Circle.exp_surjective (χ h)
    exact ⟨t, by rw [← val, hχ ((speed' t).trans ht)]⟩

#check rotationSpeed
#print axioms rotationSpeed
#check primitive_of_unit_weight
#print axioms primitive_of_unit_weight
#check fullStabilizer
#print axioms fullStabilizer
end P2B
