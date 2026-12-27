import BPeriod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open Real Module Submodule P2B
namespace P3A
abbrev E (n : ℕ) := Fin n → ℝ
abbrev Z (n : ℕ) := Fin n → ℤ
abbrev T2 := Fin 2 → Circle

def expV {n : ℕ} (x : E n) : Fin n → Circle := fun i => Circle.exp (x i)

def ivec {n : ℕ} (z : Z n) : E n := fun i => z i

theorem expV_add {n : ℕ} (x y : E n) : expV (x+y) = expV x * expV y := by
  funext i
  exact Circle.exp_add _ _

theorem expV_surj {n : ℕ} : Function.Surjective (@expV n) := by
  intro u
  choose x hx using fun i => Circle.exp_surjective (u i)
  exact ⟨x, funext hx⟩

theorem eq_speed {x y : ℝ} (eq : ∀ t, Circle.exp (t*x) = Circle.exp (t*y)) : x = y := by
  by_contra ne
  have e := eq (π / (x-y))
  apply Circle.exp_pi_ne_one
  rw [← div_mul_cancel₀ π (sub_ne_zero.mpr ne), mul_sub, Circle.exp_sub, e, div_self']

theorem expV_period {n : ℕ} (x : E n) :
    expV ((2*π) • x) = 1 ↔ ∃ z : Z n, x = ivec z := by
  constructor
  · intro h
    choose z hz using fun i => Circle.exp_eq_one.mp
      (show Circle.exp ((2*π)*x i) = 1 from congrFun h i)
    refine ⟨z, ?_⟩
    funext i
    apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
    rw [hz, mul_comm]
    rfl
  · rintro ⟨z, rfl⟩
    funext i
    exact Circle.exp_eq_one.mpr ⟨z i, mul_comm _ _⟩

variable {H : Subgroup T} (χ : H →* T2) (S : Submodule ℝ (E 3))
  (inside : ∀ x : S, expV (x : E 3) ∈ H)

def tor (x : S) : H := ⟨expV (x : E 3), inside x⟩

theorem tor_add (x y : S) :
    tor S inside (x+y) = tor S inside x * tor S inside y :=
  Subtype.ext (expV_add _ _)

theorem tor_zero : tor S inside 0 = 1 := by
  apply Subtype.ext
  funext i
  exact Circle.exp_zero

theorem tor_cont : Continuous (tor S inside) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => Circle.exp.continuous.comp ((continuous_apply i).comp continuous_subtype_val)

theorem frequencies (hc : Continuous χ) (hi : Function.Injective χ) (hd : finrank ℝ S = 2) :
    ∃ F : S ≃ₗ[ℝ] E 2, ∀ x : S, χ (tor S inside x) = expV (F x) := by
  have speed (x : S) (i : Fin 2) : ∃ c : ℝ, ∀ t : ℝ,
      χ (tor S inside (t • x)) i = Circle.exp (t*c) := by
    refine rotationSpeed _ ?_ ?_ ?_
    · exact (continuous_apply i).comp (hc.comp ((tor_cont S inside).comp (by fun_prop)))
    · rw [zero_smul, tor_zero, map_one]; rfl
    · intro t s
      rw [add_smul, tor_add, map_mul]; rfl
  choose c hc' using speed
  let F : S →ₗ[ℝ] E 2 :=
    { toFun := c
      map_add' := by
        intro x y
        funext i
        apply eq_speed
        intro t
        change Circle.exp (t*c (x+y) i) = Circle.exp (t*(c x i+c y i))
        rw [mul_add, Circle.exp_add, ← hc', ← hc', ← hc', smul_add, tor_add, map_mul]
        rfl
      map_smul' := by
        intro a x
        funext i
        apply eq_speed
        intro t
        change Circle.exp (t*c (a • x) i) = Circle.exp (t*(a*c x i))
        rw [← mul_assoc, ← hc', ← hc', smul_smul] }
  have eq (x : S) : χ (tor S inside x) = expV (F x) := by
    funext i
    simpa [expV,F] using hc' x i 1
  have hF : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    funext i
    apply eq_speed
    intro t
    have te : tor S inside (t • x) = tor S inside (t • y) :=
      hi (by rw [eq,eq,map_smul,map_smul,h])
    exact congrFun (congrArg Subtype.val te) i
  have bij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := F) (by simp [hd, E])).mp hF
  exact ⟨LinearEquiv.ofBijective F ⟨hF,bij⟩,eq⟩


theorem fullImage (hc : Continuous χ) (hi : Function.Injective χ) (hd : finrank ℝ S = 2)
    (incl : ∀ x : S, expV (x : E 3) ∈ H) :
    ∃ F : S ≃ₗ[ℝ] E 2, Function.Surjective χ ∧ Function.Surjective (tor S incl) ∧
      (∀ x : S, χ (tor S incl x) = expV (F x)) ∧
      (∀ x : S, (∃ z : Z 3, (x : E 3) = ivec z) ↔ ∃ y : Z 2, F x = ivec y) := by
  obtain ⟨F,eq⟩ := frequencies χ S incl hc hi hd
  have lift (u : T2) : ∃ x, χ (tor S incl x) = u := by
    obtain ⟨v,rfl⟩ := expV_surj u
    exact ⟨F.symm v, by rw [eq,F.apply_symm_apply]⟩
  refine ⟨F,?_,?_,eq,?_⟩
  · intro u
    obtain ⟨x,hx⟩ := lift u
    exact ⟨_,hx⟩
  · intro h
    obtain ⟨x,hx⟩ := lift (χ h)
    exact ⟨x,hi hx⟩
  · intro x
    rw [← expV_period, ← expV_period, ← map_smul, ← eq]
    change (tor S incl ((2*π) • x)).val = (1 : H).val ↔ _
    rw [Subtype.val_inj, ← map_one χ, hi.eq_iff]

theorem weightEquiv [CompactSpace H] (hc : Continuous χ) (hi : Function.Injective χ)
    (hd : finrank ℝ S = 2) (incl : ∀ x : S, expV (x : E 3) ∈ H) :
    ∃ e : H ≃ₜ* T2, (∀ h, e h = χ h) ∧ ConnectedSpace H := by
  obtain ⟨F,hs,ht,_,_⟩ := fullImage χ S hc hi hd incl
  let m := MulEquiv.ofBijective χ ⟨hi,hs⟩
  let e : H ≃ₜ* T2 := { m with
    continuous_toFun := hc
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := m.toEquiv) hc }
  exact ⟨e,fun h => rfl, Function.Surjective.connectedSpace ht (tor_cont S incl)⟩

#check frequencies
#print axioms frequencies
#check fullImage
#print axioms fullImage
#check weightEquiv
#print axioms weightEquiv
end P3A