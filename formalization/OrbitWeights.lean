import Orbit
import WeightsSystem

/-! Identify both side circles in the original period lattice. -/

noncomputable section
open P3A P2B Set

namespace P6

def pair : (Circle × T2) ≃* Tor where
  toFun p := (p.1, p.2 0, p.2 1)
  invFun p := (p.1, fun i => if i = 0 then p.2.1 else p.2.2)
  left_inv p := by
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {H : Subgroup T} {S : Submodule ℝ (E 3)} (B : Splitting H S)

def coordinates : T ≃* Tor := B.Q.toMulEquiv.symm.trans pair

theorem coordinates_Q (t : Circle) (u : T2) :
    coordinates B (B.Q (t,u)) = (t, u 0, u 1) :=
  congrArg pair (B.Q.symm_apply_apply _)

theorem coordinates_axis (i : Fin 2) (t : Circle) :
    coordinates B (axis B.e i t).val =
      (1, if i = 0 then t else 1, if i = 1 then t else 1) := by
  have he : (axis B.e i t).val = B.Q (1,B.e (axis B.e i t)) := by
    rw [B.split_eq, map_one, one_mul, B.e.symm_apply_apply]
  rw [he, coordinates_Q, axis_image]
  fin_cases i <;> simp

namespace Chart

variable {X : Type*} [TopologicalSpace X] {ρ : T → X → X}
  {μ : X → Plane} {a : ℝ} (c : Chart ρ μ a)

/-- The circle parameter has the integral orientation fixed by P3. -/
theorem integral_axes (h : c.split = coordinates B) :
    (∀ i : Fin 2, Primitive (B.U (0,coordZ i))) ∧
    (∀ t, c.first (Circle.exp t) = wind (B.U (0,coordZ 0)) t) ∧
    (∀ t, c.second (Circle.exp t) = wind (B.U (0,coordZ 1)) t) := by
  refine ⟨fun i => (B.axis_primitive i).1, ?_, ?_⟩
  · intro t
    apply c.split.injective
    rw [c.split_first, ← (B.axis_primitive 0).2 t, h, coordinates_axis]
    rfl
  · intro t
    apply c.split.injective
    rw [c.split_second, ← (B.axis_primitive 1).2 t, h, coordinates_axis]
    rfl

theorem integral_stabilizers (h : c.split = coordinates B) {x : X} (hx : x ∈ c.e.source) :
    (μ x = 0 → ∀ g, ρ g x = x ↔ g ∈ H) ∧
    ((μ x).1 = 0 → 0 < (μ x).2 → ∀ g, ρ g x = x ↔ g ∈ range (wind (B.U (0,coordZ 0)))) ∧
    (0 < (μ x).1 → (μ x).2 = 0 → ∀ g, ρ g x = x ↔ g ∈ range (wind (B.U (0,coordZ 1)))) ∧
    (0 < (μ x).1 → 0 < (μ x).2 → ∀ g, ρ g x = x ↔ g = 1) := by
  obtain ⟨_,hf,hs⟩ := c.integral_axes B h
  refine ⟨?_, ?_, ?_, fun h₁ h₂ g => c.interior g hx h₁ h₂⟩
  · intro hz g
    rw [c.corner g hx hz, h]
    obtain ⟨⟨t,u⟩,rfl⟩ := B.Q.surjective g
    rw [coordinates_Q, B.inStabilizer]
  · intro h₁ h₂ g
    rw [c.first_side g hx h₁ h₂]
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨t,rfl⟩ := Circle.exp_surjective u
      exact ⟨t,(hf t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_,hf t⟩
  · intro h₁ h₂ g
    rw [c.second_side g hx h₁ h₂]
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨t,rfl⟩ := Circle.exp_surjective u
      exact ⟨t,(hs t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨_,hs t⟩

end Chart
end P6

#check P6.pair
#print axioms P6.pair
#check P6.coordinates
#print axioms P6.coordinates
#check P6.coordinates_Q
#print axioms P6.coordinates_Q
#check P6.coordinates_axis
#print axioms P6.coordinates_axis
#check P6.Chart.integral_axes
#print axioms P6.Chart.integral_axes
#check P6.Chart.integral_stabilizers
#print axioms P6.Chart.integral_stabilizers
