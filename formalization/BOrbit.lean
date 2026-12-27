import BRigid
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

open Module Submodule Filter Topology
open scoped InnerProductSpace
namespace P2B
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
  [MulAction T Y] [FaithfulSMul T Y] [ContinuousSMul T Y]

/-- An actual torus orbit in an equivariant chart. The two velocities are chosen
real orthonormal, and the imaginary pairing vanishes by orbit isotropy. -/
theorem orbitRotation (p : Y) (dim : finrank ℂ V = 3)
    (D : MulAction.stabilizer T p → V ≃ₗᵢ[ℂ] V)
    (mult : ∀ h k x, D (h*k) x = D h (D k x))
    (cont : ∀ x, Continuous (fun h => D h x))
    (linear : ∀ (h : T) (q : Y), h • q = q →
      ∃ (c : OpenPartialHomeomorph Y V) (L : V →ₗ[ℂ] V),
        q ∈ c.source ∧ ∀ y ∈ c.source, h • y ∈ c.source ∧ c (h • y) = L (c y))
    (c : OpenPartialHomeomorph Y V) (cp : p ∈ c.source)
    (eqv : ∀ (h : MulAction.stabilizer T p) y, y ∈ c.source →
        h.val • y ∈ c.source ∧ c (h.val • y) = D h (c y))
    (a : Fin 2 → Fin 3 → ℝ) (e : Fin 2 → V)
    (vel : ∀ i, HasDerivAt (fun t => c (orbit (a i) t • p)) (e i) 0)
    (orth : ∀ i j, (⟪e i,e j⟫_ℂ).re = if i = j then 1 else 0)
    (iso : ∀ i j, (⟪e i,e j⟫_ℂ).im = 0)
    (v : Fin 3 → ℝ) (hv : v ≠ 0) (hs : ∀ t, orbit v t • p = p) :
    finrank ℂ (span ℂ (Set.range e))ᗮ = 1 ∧ ∃ n : Fin 3 → ℤ, Primitive n ∧
      (∀ t, ∃ h : MulAction.stabilizer T p, h.val = wind n t ∧
         ∀ z ∈ (span ℂ (Set.range e))ᗮ, D h z = (Circle.exp t : ℂ) • z) ∧
      (∀ h : MulAction.stabilizer T p, ∃ t, h.val = wind n t) := by
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    apply Complex.ext
    · rw [orth]
      split <;> simp
    · rw [iso]
      split <;> simp
  apply facetRotation p dim e he.linearIndependent D mult cont _ linear ⟨c,cp,eqv⟩ v hv hs
  intro h i
  let L := (D h).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hd := L.hasFDerivAt.comp_hasDerivAt (0:ℝ) (vel i)
  apply hd.unique
  apply (vel i).congr_of_eventuallyEq
  have co : Continuous (fun t => orbit (a i) t) :=
    continuous_pi fun j => Circle.exp.continuous.comp (by fun_prop)
  have start : orbit (a i) 0 = 1 := by funext j; simp [orbit]
  have mem : ∀ᶠ t in 𝓝 (0:ℝ), orbit (a i) t • p ∈ c.source :=
    (co.smul continuous_const).continuousAt (c.open_source.mem_nhds (by simpa [start]))
  filter_upwards [mem] with t ht
  change D h (c (orbit (a i) t • p)) = c (orbit (a i) t • p)
  rw [← (eqv h _ ht).2, ← mul_smul, mul_comm, mul_smul, show h.val • p = p from h.property]

#check orbitRotation
#print axioms orbitRotation
end P2B
