import BNormal
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Algebra.MulAction

open Module Submodule
namespace P2B
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- Connected propagation of a fixed open germ using local linearity
only at the fixed points of a single element. -/
theorem propagate (f : Y → Y) (hf : Continuous f)
    (linear : ∀ q, f q = q → ∃ (c : OpenPartialHomeomorph Y V) (L : V →ₗ[ℂ] V),
      q ∈ c.source ∧ ∀ y ∈ c.source, f y ∈ c.source ∧ c (f y) = L (c y))
    (germ : (interior {y | f y = y}).Nonempty) : ∀ y, f y = y := by
  let F := {y | f y = y}
  have closed : IsClosed F := isClosed_eq hf continuous_id
  have cl : IsClosed (interior F) := by
    apply isClosed_of_closure_subset
    intro q hq
    obtain ⟨c, L, hsrc, law⟩ := linear q (closure_minimal interior_subset closed hq)
    let K := L.eqLocus LinearMap.id
    have op := c.isOpen_image_source_inter (isOpen_interior (s := F))
    have sub : c '' (c.source ∩ interior F) ⊆ (K : Set V) := by
      rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
      change L (c y) = c y
      have fy : f y = y := interior_subset hy'
      rw [← (law y hy).2, fy]
    have ktop : K = ⊤ := by
      apply K.eq_top_of_nonempty_interior'
      obtain ⟨y, hy⟩ := mem_closure_iff.mp hq c.source c.open_source hsrc
      exact ⟨c y, interior_maximal sub op ⟨y, hy, rfl⟩⟩
    have all : c.source ⊆ F := by
      intro y hy
      have mem : c y ∈ K := by rw [ktop]; trivial
      exact c.injOn (law y hy).1 hy ((law y hy).2.trans mem)
    exact interior_maximal all c.open_source hsrc
  have top : interior F = Set.univ := IsClopen.eq_univ ⟨cl, isOpen_interior⟩ germ
  exact fun y => interior_subset (show y ∈ interior F by rw [top]; trivial)

variable [FiniteDimensional ℂ V] [MulAction T Y] [FaithfulSMul T Y] [ContinuousSMul T Y]

/-- Synthesis with Bochner charts as a still-unproved prerequisite.
The stabilizer is the actual full subgroup of the action. -/
theorem facetRotation (p : Y) (dim : finrank ℂ V = 3)
    (e : Fin 2 → V) (he : LinearIndependent ℂ e)
    (D : MulAction.stabilizer T p → V ≃ₗᵢ[ℂ] V)
    (mult : ∀ h k x, D (h*k) x = D h (D k x))
    (cont : ∀ x, Continuous (fun h => D h x))
    (fix : ∀ h i, D h (e i) = e i)
    (linear : ∀ (h : T) (q : Y), h • q = q →
      ∃ (c : OpenPartialHomeomorph Y V) (L : V →ₗ[ℂ] V),
        q ∈ c.source ∧ ∀ y ∈ c.source, h • y ∈ c.source ∧ c (h • y) = L (c y))
    (atp : ∃ c : OpenPartialHomeomorph Y V, p ∈ c.source ∧
      ∀ (h : MulAction.stabilizer T p) y, y ∈ c.source →
        h.val • y ∈ c.source ∧ c (h.val • y) = D h (c y))
    (v : Fin 3 → ℝ) (hv : v ≠ 0) (hs : ∀ t, orbit v t • p = p) :
    finrank ℂ (span ℂ (Set.range e))ᗮ = 1 ∧ ∃ n : Fin 3 → ℤ, Primitive n ∧
      (∀ t, ∃ h : MulAction.stabilizer T p, h.val = wind n t ∧
         ∀ z ∈ (span ℂ (Set.range e))ᗮ, D h z = (Circle.exp t : ℂ) • z) ∧
      (∀ h : MulAction.stabilizer T p, ∃ t, h.val = wind n t) := by
  have rigid : ∀ h, (∀ x, D h x = x) → ∀ y : Y, h.val • y = y := by
    intro h idd
    apply propagate (fun y => h.val • y) (continuous_const.smul continuous_id) (linear h.val)
    obtain ⟨c, hp, heq⟩ := atp
    refine ⟨p, interior_maximal ?_ c.open_source hp⟩
    intro y hy
    obtain ⟨hy', eq⟩ := heq h y hy
    exact c.injOn hy' hy (eq.trans (idd _))
  obtain ⟨one, χ, cχ, inj, rot⟩ := normalRotation p dim e he D mult cont fix rigid
  obtain ⟨n, prim, gen, all⟩ := fullStabilizer (MulAction.stabilizer T p) χ inj cχ v hv hs
  refine ⟨one, n, prim, ?_, all⟩
  intro t
  obtain ⟨h, ht, eq⟩ := gen t
  exact ⟨h, ht, fun z hz => by rw [rot h z hz, eq]⟩

#check propagate
#print axioms propagate
#check facetRotation
#print axioms facetRotation
end P2B
