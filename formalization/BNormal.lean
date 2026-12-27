import BPeriod
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.GroupTheory.GroupAction.Basic

open scoped InnerProductSpace
open Module Submodule
namespace P2B

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {Y : Type*} [MulAction T Y] [FaithfulSMul T Y]

/-- At the chosen point, e consists of two independent complexified orbit directions.
D is the stabilizer's unitary tangent representation. Rigidity is a separate input. -/
theorem normalRotation (p : Y) (dim : finrank ℂ V = 3)
    (e : Fin 2 → V) (he : LinearIndependent ℂ e)
    (D : MulAction.stabilizer T p → V ≃ₗᵢ[ℂ] V)
    (mult : ∀ h k x, D (h*k) x = D h (D k x))
    (cont : ∀ x, Continuous (fun h => D h x))
    (fix : ∀ h i, D h (e i) = e i)
    (rigid : ∀ h, (∀ x, D h x = x) → ∀ y : Y, h.val • y = y) :
    finrank ℂ (span ℂ (Set.range e))ᗮ = 1 ∧
      ∃ χ : MulAction.stabilizer T p →* Circle, Continuous χ ∧ Function.Injective χ ∧
      ∀ h, ∀ z ∈ (span ℂ (Set.range e))ᗮ, D h z = (χ h : ℂ) • z := by
  let K := span ℂ (Set.range e)
  have kd : finrank ℂ K = 2 := by simpa [K] using finrank_span_eq_card he
  have wd : finrank ℂ Kᗮ = 1 := by
    have ht := K.finrank_add_finrank_orthogonal
    omega
  refine ⟨wd, ?_⟩
  have kfix (h) : ∀ y ∈ K, D h y = y := by
    have le : K ≤ (D h).toLinearEquiv.toLinearMap.eqLocus LinearMap.id := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact fix h i
    exact fun _ hy => le hy
  have inv (h) (z : Kᗮ) : D h z ∈ Kᗮ := by
    rw [mem_orthogonal]
    intro y hy
    rw [← kfix h y hy, LinearIsometryEquiv.inner_map_map]
    exact (mem_orthogonal K _).mp z.property y hy
  obtain ⟨w, hw, hspan⟩ := finrank_eq_one_iff'.mp wd
  have wn : (w : V) ≠ 0 := fun eq => hw (Subtype.ext eq)
  have rot (h) : ∃ c : ℂ, D h w = c • (w : V) := by
    obtain ⟨c, eq⟩ := hspan ⟨_, inv h w⟩
    exact ⟨c, congrArg Subtype.val eq.symm⟩
  choose c hc using rot
  have unit (h) : ‖c h‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr wn)
    rw [one_mul, ← norm_smul, ← hc, LinearIsometryEquiv.norm_map]
  let a : MulAction.stabilizer T p → Circle := fun h => ⟨c h, mem_sphere_zero_iff_norm.mpr (unit h)⟩
  have prod (h k) : a (h*k) = a h * a k := by
    apply Circle.ext
    change c (h*k) = c h * c k
    apply (smul_left_inj wn).mp
    rw [← hc, mult, hc k, map_smul, hc h, mul_comm, mul_smul]
  let χ := MonoidHom.mk' a prod
  have rotall (h) (z : V) (hz : z ∈ Kᗮ) : D h z = (χ h : ℂ) • z := by
    obtain ⟨b, eq⟩ := hspan ⟨z,hz⟩
    have ze : z = b • (w : V) := congrArg Subtype.val eq.symm
    change D h z = c h • z
    rw [ze, map_smul, hc, smul_comm]
  refine ⟨χ, ?_, ?_, rotall⟩
  · have cc : Continuous c := by
      have formula : c = fun h => ⟪(w:V), D h w⟫_ℂ / ⟪(w:V), (w:V)⟫_ℂ := by
        funext h
        rw [hc, inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr wn)]
      rw [formula]
      exact (continuous_const.inner (cont w)).div_const _
    exact cc.subtype_mk _
  · rw [injective_iff_map_eq_one]
    intro h eq
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := Y)
    intro y
    change h.val • y = (1 : T) • y
    rw [one_smul]
    apply rigid h _ y
    intro x
    obtain ⟨u, hu, z, hz, rfl⟩ := K.exists_add_mem_mem_orthogonal x
    rw [map_add, kfix h u hu, rotall h z hz, eq, Circle.coe_one, one_smul]

#check normalRotation
#print axioms normalRotation
end P2B
