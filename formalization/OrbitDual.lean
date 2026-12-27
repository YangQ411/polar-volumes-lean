import OrbitIntegral
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Work in the actual real dual, even when the real Reeb direction is
not a circle of the splitting. -/

noncomputable section
open Set P3A P2B Module

namespace P6

abbrev Dual := E 3 →L[ℝ] ℝ

variable {H : Subgroup T} {S : Submodule ℝ (E 3)}
  (B : Splitting H S) (b : E 3)

/-- The three independent moment evaluations, ordered as in the cone chart. -/
def evaluations : Dual →ₗ[ℝ] Values where
  toFun ℓ := (ℓ b, ℓ (ivec (B.U (0,coordZ 0))), ℓ (ivec (B.U (0,coordZ 1))))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evaluations_injective (hb : b ∉ S) : Function.Injective (evaluations B b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro ℓ h
  change (ℓ b, ℓ (ivec (B.U (0,coordZ 0))), ℓ (ivec (B.U (0,coordZ 1)))) = (0,0,0) at h
  simp only [Prod.mk.injEq, B.realAxis] at h
  have hz (x : E 2) : ℓ (B.F.symm x : E 3) = 0 := by
    have hx : x = x 0 • ivec (coordZ 0) + x 1 • ivec (coordZ 1) := by
      funext i
      fin_cases i <;> simp [coordZ,ivec]
    rw [hx, map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul,
      Submodule.coe_smul, map_add, map_smul, map_smul, h.2.1, h.2.2]
    simp
  obtain ⟨⟨t,y⟩,ht⟩ := B.A.surjective b
  rw [B.real_eq] at ht
  have hn : t ≠ 0 := by
    rintro rfl
    simp only [zero_smul,zero_add] at ht
    exact hb (ht ▸ (B.F.symm y).property)
  have hw : ℓ (ivec B.w) = 0 := by
    have he := congrArg ℓ ht
    rw [map_add, map_smul, hz, add_zero, h.1, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hn
  ext x
  obtain ⟨⟨s,z⟩,rfl⟩ := B.A.surjective x
  rw [B.real_eq, map_add, map_smul, hw, hz, smul_zero, add_zero]
  rfl

theorem dualCoordinates (hb : b ∉ S) :
    ∃ L : Dual ≃L[ℝ] Values, ∀ ℓ, L ℓ = evaluations B b ℓ := by
  have hi := evaluations_injective B b hb
  have hd : finrank ℝ Dual = finrank ℝ Values := by
    let e : (E 3 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Dual := LinearMap.toContinuousLinearMap
    rw [← e.finrank_eq, Module.finrank_linearMap]
    simp [Values, Plane, E, Module.finrank_prod]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := evaluations B b) hd).mp hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi, hs⟩).toContinuousLinearEquiv, fun _ => rfl⟩

/-- Transfer link convexity charts to the real dual in a fixed target space. -/
theorem Chart.dual {X : Type*} [TopologicalSpace X] {ρ : T → X → X}
    {μ : X → Plane} {a : ℝ} (c : Chart ρ μ a) (hb : b ∉ S)
    (ν : X → Dual) (hn : ∀ x ∈ c.e.source, evaluations B b (ν x) = (1/2, μ x)) :
    TauCeti.IsConvexChart ν c.e.source ∧
    ∀ x ∈ c.e.source, c.e.source ∩ ν ⁻¹' {ν x} = range (fun g => ρ g x) := by
  obtain ⟨L,hL⟩ := dualCoordinates B b hb
  let f : Plane →ᵃ[ℝ] Values := {
    toFun p := (1/2, p)
    linear := LinearMap.inr ℝ ℝ Plane
    map_vadd' := by intro x p; simp }
  apply c.affine_transfer ν (L.symm.toLinearEquiv.toLinearMap.toAffineMap.comp f)
    (fun v => (L v).2) L.continuous.snd
  · intro p
    change (L (L.symm (1/2, p))).2 = p
    rw [L.apply_symm_apply]
  · intro x hx
    change ν x = L.symm (1/2, μ x)
    rw [← hn x hx, ← hL, L.symm_apply_apply]

theorem ConeChart.dual {Y : Type*} [TopologicalSpace Y] {ρ : T → Y → Y}
    {M : Y → Dual} {I : Set ℝ} {a : ℝ}
    (c : ConeChart ρ (evaluations B b ∘ M) I a) (hb : b ∉ S) :
    TauCeti.IsConvexChart M c.e.source ∧
    ∀ y ∈ c.e.source, c.e.source ∩ M ⁻¹' {M y} = range (fun g => ρ g y) := by
  obtain ⟨L,hL⟩ := dualCoordinates B b hb
  constructor
  · have he : L.symm ∘ (evaluations B b ∘ M) = M := by
      funext y
      rw [Function.comp_apply, Function.comp_apply, ← hL, L.symm_apply_apply]
    have hc := c.isConvexChart.continuousLinearEquiv_comp L.symm
    rwa [he] at hc
  · intro y hy
    rw [← c.fiber hy]
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Function.comp_apply,
      (evaluations_injective B b hb).eq_iff]

end P6

#check P6.evaluations
#print axioms P6.evaluations
#check P6.evaluations_injective
#print axioms P6.evaluations_injective
#check P6.dualCoordinates
#print axioms P6.dualCoordinates
#check P6.Chart.dual
#print axioms P6.Chart.dual
#check P6.ConeChart.dual
#print axioms P6.ConeChart.dual
