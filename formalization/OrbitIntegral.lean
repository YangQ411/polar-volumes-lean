import OrbitCone
import OrbitWeights

/-! P6 transported to the original integral torus, on both the cone
and the same tube restricted along the link inclusion. -/

noncomputable section
open Set P3A P2B

namespace P6.ConeChart

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
  {ρ : T → Y → Y} {ν : Y → Values} {I : Set ℝ} {a : ℝ}
  (c : ConeChart ρ ν I a)
  {H : Subgroup T} {S : Submodule ℝ (E 3)} (B : Splitting H S)
  (hs : c.split = coordinates B)

include hs in
theorem integral_stabilizers {y : Y} (hy : y ∈ c.e.source) :
    (∀ i : Fin 2, Primitive (B.U (0,coordZ i))) ∧
    ((ν y).2 = 0 → ∀ g, ρ g y = y ↔ g ∈ H) ∧
    ((ν y).2.1 = 0 → 0 < (ν y).2.2 → ∀ g, ρ g y = y ↔ g ∈ range (wind (B.U (0,coordZ 0)))) ∧
    (0 < (ν y).2.1 → (ν y).2.2 = 0 → ∀ g, ρ g y = y ↔ g ∈ range (wind (B.U (0,coordZ 1)))) ∧
    (0 < (ν y).2.1 → 0 < (ν y).2.2 → ∀ g, ρ g y = y ↔ g = 1) := by
  let d : Chart (fun g : T => act (coordinates B g)) moment a :=
    { pos := c.pos
      e := (Chart.standard c.pos).e
      target_eq := rfl
      normal := fun _ _ => rfl
      split := coordinates B
      inv := fun g => (Chart.standard c.pos).inv (coordinates B g)
      equiv := fun _ _ _ => rfl }
  let z := (c.e y).2
  have hz : z ∈ d.e.source := (show c.e y ∈ I ×ˢ tube a from
    c.target_eq ▸ c.e.map_source hy).2
  have he : (ν y).2 = moment z := congrArg Prod.snd (c.normal _ hy)
  have hfix (g : T) : ρ g y = y ↔ act (coordinates B g) z = z := by
    rw [c.stabilizer g hy, hs, fixed, he]
  refine ⟨fun i => (B.axis_primitive i).1, ?_⟩
  simp only [hfix, he]
  exact d.integral_stabilizers B rfl hz

include hs in
/-- Same cone, same representation and the same local fiber through every
point of the normalized link. -/
theorem normalized (i : X → Y) (pr : Y → X) (hi : Continuous i) (hp : Continuous pr)
    (left : Function.LeftInverse pr i) (hr : ∀ x, (ν (i x)).1 = 1/2)
    (right : ∀ y ∈ c.e.source, (ν y).1 = 1/2 → i (pr y) = y)
    (σ : T → X → X) (compat : ∀ g x, i (σ g x) = ρ g (i x)) :
    let μ := fun x => (ν (i x)).2
    let U := i ⁻¹' c.e.source
    ∃ d : Chart σ μ a, d.e.source = U ∧ d.split = coordinates B ∧
      TauCeti.IsConvexChart μ U ∧ μ '' U = box a ∧
      (∀ x ∈ U, U ∩ μ ⁻¹' {μ x} = range (fun g => σ g x)) ∧
      (∀ x ∈ U, μ x = 0 →
        Nonempty (↥(U \ range (fun g => σ g x)) ≃ₜ Circle × ↥(Chart.punctured a))) := by
  let d := c.link i pr hi hp left hr right σ compat
  exact ⟨d, rfl, hs, d.isConvexChart, d.image_eq,
    fun _ hx => d.fiber hx, fun _ hx hz => ⟨d.puncturedProduct hx hz⟩⟩

end P6.ConeChart

#check P6.ConeChart.integral_stabilizers
#print axioms P6.ConeChart.integral_stabilizers
#check P6.ConeChart.normalized
#print axioms P6.ConeChart.normalized
