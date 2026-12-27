import RoundTwo.Fiber
import Results.Separation

/-! # One principal open for the full valid algebra and the signed scalar -/
noncomputable section
namespace RoundTwo.EOpen
open Gen PolarVolumes.Incidence PolarVolumes.Fields

variable {n : ℕ} (a : Index n → ℂ × ℂ)

abbrev Point := {x : ℂ × ℂ // Clearing.localized (σ n) a 0 x}
def area (x : Point a) : ℂ := Clearing.value (σ n) a 0 x.val

theorem observable (x : Point a) :
    area a x = twiceArea (σ n) (chart a x.val) / 2 :=
  Clearing.value_field (σ n) 0 a x.val (Cyclic.rotate_ne n)
    ((Clearing.localized_iff (σ n) a 0 x.val (Cyclic.rotate_ne n)).mp x.property)

theorem separates {g : Params n} (h : SeparatedOpen (σ n) g) (hg : tupleEval ℚ a g ≠ 0) :
    Function.Injective (area a) := by
  intro x y hxy
  have hc (z : Point a) := (Clearing.localized_iff (σ n) a 0 z.val (Cyclic.rotate_ne n)).mp z.property
  rw [observable, observable] at hxy
  exact Subtype.ext (specialized_separation (σ n) h a hg _ _ (hc x) (hc y) hxy)

structure Separated : Prop where
  full : Fiber.Good a
  normalize : ∀ x : Point a, area a x = twiceArea (σ n) (chart a x.val) / 2
  injective : Function.Injective (area a)
  values : Nonempty (Fin (budget (n+3)) ≃ Set.range (area a))

theorem combine (hf : Fiber.Good a) (hi : Function.Injective (area a)) : Separated a := by
  obtain ⟨e⟩ := hf.2.2.2.2
  exact ⟨hf,observable a,hi,⟨e.trans (Equiv.ofInjective (area a) hi)⟩⟩

theorem common (n : ℕ) :
    ∃ g : Params n, g ≠ 0 ∧ Fiber.Meets g ∧
      ∀ a : Index n → ℂ × ℂ, tupleEval ℚ a g ≠ 0 → Separated a := by
  obtain ⟨gc,hc,_,hc'⟩ := (Fiber.R6c_REDUCED n).2
  obtain ⟨gs,hs,hs'⟩ := exists_separated_open n
  have hg := mul_ne_zero hc hs
  refine ⟨gc*gs,hg,Fiber.meets hg,?_⟩
  intro a ha
  rw [map_mul] at ha
  exact combine a (hc' a (left_ne_zero_of_mul ha)) (separates a hs' (right_ne_zero_of_mul ha))

theorem triangle {b : Index 0 → ℂ × ℂ} (h : Separated b) :
    Nonempty (Fin 1 ≃ Point b) ∧ Nonempty (Fin 1 ≃ Set.range (area b)) :=
  ⟨h.full.2.2.2.2,h.values⟩

end RoundTwo.EOpen
