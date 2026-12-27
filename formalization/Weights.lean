import BNormal
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

noncomputable section
open Real Module Submodule P2B
open scoped InnerProductSpace
namespace P3A
section Representation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {H : Subgroup T} (D : H → W ≃ₗᵢ[ℂ] W)
  (mult : ∀ h k x, D (h*k) x = D h (D k x))
  (cont : ∀ x, Continuous (fun h => D h x))

include mult in
theorem invariantLine (dim : finrank ℂ W = 2) :
    ∃ L : Submodule ℂ W, finrank ℂ L = 1 ∧ ∀ h x, x ∈ L → D h x ∈ L := by
  have : Nontrivial W := nontrivial_of_finrank_pos (by rw [dim]; decide : 0 < finrank ℂ W)
  by_cases all : ∀ h, ∃ c : ℂ, ∀ x, D h x = c • x
  · obtain ⟨x,hx⟩ := exists_ne (0 : W)
    refine ⟨ℂ ∙ x, finrank_span_singleton hx, ?_⟩
    intro h y hy
    obtain ⟨c,hc⟩ := all h
    rw [hc]
    exact Submodule.smul_mem _ _ hy
  push Not at all
  obtain ⟨k,hk⟩ := all
  let A := (D k).toLinearEquiv.toLinearMap
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
  let L := Module.End.eigenspace A c
  have ne : L ≠ ⊤ := by
    intro eq
    obtain ⟨x,hx⟩ := hk c
    exact hx (Module.End.mem_eigenspace_iff.mp (show x ∈ L by rw [eq]; trivial))
  have pos : 0 < finrank ℂ L := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr (show L ≠ ⊥ from hc))
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ne)
  rw [finrank_top] at lt
  refine ⟨L, by omega, ?_⟩
  intro h x hx
  apply Module.End.mem_eigenspace_iff.mpr
  change D k (D h x) = c • D h x
  have he : D k x = c • x := Module.End.mem_eigenspace_iff.mp hx
  rw [← mult, mul_comm, mult, he, map_smul]

include mult cont in
theorem lineCharacter (L : Submodule ℂ W) (d : finrank ℂ L = 1)
    (inv : ∀ h x, x ∈ L → D h x ∈ L) :
    ∃ χ : H →* Circle, Continuous χ ∧ ∀ h x, x ∈ L → D h x = (χ h : ℂ) • x := by
  obtain ⟨w, hw, hspan⟩ := finrank_eq_one_iff'.mp d
  have wn : (w : W) ≠ 0 := fun eq => hw (Subtype.ext eq)
  have rot (h) : ∃ c : ℂ, D h w = c • (w : W) := by
    obtain ⟨c, eq⟩ := hspan ⟨_, inv h w w.property⟩
    exact ⟨c, congrArg Subtype.val eq.symm⟩
  choose c hc using rot
  have unit (h) : ‖c h‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr wn)
    rw [one_mul, ← norm_smul, ← hc, LinearIsometryEquiv.norm_map]
  let a : H → Circle := fun h => ⟨c h, mem_sphere_zero_iff_norm.mpr (unit h)⟩
  have prod (h k) : a (h*k) = a h * a k := by
    apply Circle.ext
    change c (h*k) = c h * c k
    apply (smul_left_inj wn).mp
    rw [← hc, mult, hc k, map_smul, hc h, mul_comm, mul_smul]
  refine ⟨MonoidHom.mk' a prod, ?_, ?_⟩
  · have cc : Continuous c := by
      have formula : c = fun h => ⟪(w:W), D h w⟫_ℂ / ⟪(w:W), (w:W)⟫_ℂ := by
        funext h
        rw [hc, inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr wn)]
      rw [formula]
      exact (continuous_const.inner (cont w)).div_const _
    exact cc.subtype_mk _
  · intro h z hz
    obtain ⟨b, eq⟩ := hspan ⟨z,hz⟩
    have ze : z = b • (w : W) := congrArg Subtype.val eq.symm
    change D h z = c h • z
    rw [ze, map_smul, hc, smul_comm]

include mult cont in
theorem diagonal (dim : finrank ℂ W = 2)
    (faith : ∀ h, (∀ x, D h x = x) → h = 1) :
    ∃ (L : Submodule ℂ W) (χ : H →* (Fin 2 → Circle)),
      finrank ℂ L = 1 ∧ finrank ℂ Lᗮ = 1 ∧ Continuous χ ∧ Function.Injective χ ∧
      (∀ h x, x ∈ L → D h x = (χ h 0 : ℂ) • x) ∧
      (∀ h x, x ∈ Lᗮ → D h x = (χ h 1 : ℂ) • x) := by
  obtain ⟨L,d,inv⟩ := invariantLine D mult dim
  have e : finrank ℂ Lᗮ = 1 := by have := L.finrank_add_finrank_orthogonal; omega
  obtain ⟨a,ca,ha⟩ := lineCharacter D mult cont L d inv
  have idD (x) : D 1 x = x := (D 1).injective (by rw [← mult, one_mul])
  have inv' (h x) (hx : x ∈ Lᗮ) : D h x ∈ Lᗮ := by
    rw [mem_orthogonal]
    intro y hy
    have ey : D h (D h⁻¹ y) = y := by rw [← mult, mul_inv_cancel, idD]
    rw [← ey, LinearIsometryEquiv.inner_map_map]
    exact (mem_orthogonal L _).mp hx _ (inv h⁻¹ _ hy)
  obtain ⟨b,cb,hb⟩ := lineCharacter D mult cont Lᗮ e inv'
  let χ := MonoidHom.pi (![a,b] : Fin 2 → H →* Circle)
  refine ⟨L,χ,d,e,continuous_pi ?_,?_,ha,hb⟩
  · intro i
    fin_cases i
    · exact ca
    · exact cb
  · rw [injective_iff_map_eq_one]
    intro h hh
    have za : a h = 1 := congrFun hh 0
    have zb : b h = 1 := congrFun hh 1
    apply faith
    intro x
    obtain ⟨u,hu,z,hz,rfl⟩ := L.exists_add_mem_mem_orthogonal x
    rw [map_add, ha h u hu, hb h z hz, za, zb, Circle.coe_one, one_smul, one_smul]

#check diagonal
#print axioms diagonal
end Representation
end P3A