import Consumer.Controls
import RoundTwoPlus.Specialization
import RoundTwo.EReal

/-! Independent clients of the joined generic and arithmetic theorem. -/
noncomputable section
namespace Consumer
open RoundTwo RoundTwo.Gen RoundTwoPlus PolarVolumes.Incidence PolarVolumes.Fields
open Polynomial IntermediateField

/-- Every selected tuple really has a valid real fiber. We use only the
existence of a localized point from the historical real theorem. -/
theorem validFiber (k : ℕ) (F : Polynomial (Params k)) (g : Params k)
    (q : Index k → ℚ × ℚ) (h : Good k F g q) :
    ∃ x : ℝ × ℝ,
      Clearing.localized (σ k) (fun i => (((q i).1 : ℝ), ((q i).2 : ℝ))) 0 x := by
  obtain ⟨P, _, _, _, _, _, _, H⟩ := (EReal.real k).strict _ h.strict
  obtain ⟨z, ⟨hz, hm⟩, _⟩ := H.unique
  exact ⟨_, (H.at_min z hz hm).valid⟩

/-- Every valid real point above the same selected q has an algebraic signed
area of the expected field degree. The factor of two is explicit. -/
theorem signedRoot (k : ℕ) (F : Polynomial (Params k)) (g : Params k)
    (q : Index k → ℚ × ℚ) (h : Good k F g q) (x : ℝ × ℝ)
    (hx : Clearing.localized (σ k) (fun i => (((q i).1 : ℝ), ((q i).2 : ℝ))) 0 x) :
    let a : Index k → ℝ × ℝ := fun i => (((q i).1 : ℝ), ((q i).2 : ℝ))
    let y := twiceArea (σ k) (chart a x) / 2
    aeval y (fiberPolynomial k F q) = 0 ∧
      IsAlgebraic ℚ y ∧ Module.finrank ℚ ℚ⟮y⟯ = budget (k+3) := by
  intro a y
  have hr : aeval y (fiberPolynomial k F q) = 0 := by
    unfold y
    rw [← RoundTwoPlus.normalization k a x hx]
    exact h.valid x hx
  exact ⟨hr, rootDegree k _ h.irreducible h.degree y hr⟩

/-- The exclusion can depend on the polynomial returned earlier. Choose its
leading coefficient times an arbitrary row coordinate to protect both. -/
theorem joint (k : ℕ) (i : Ix k) :
    ∃ (F : Polynomial (Params k)) (q : Index k → ℚ × ℚ),
      Relation k F ∧ Good k F (F.leadingCoeff * MvPolynomial.X i) q ∧
      tupleEval ℚ q (MvPolynomial.X i) ≠ 0 ∧
      (fiberPolynomial k F q).natDegree = F.natDegree ∧
      ∃ x : ℝ × ℝ, Clearing.localized (σ k)
        (fun j => (((q j).1 : ℝ), ((q j).2 : ℝ))) 0 x := by
  obtain ⟨F, h, chooseQ⟩ := RoundTwoPlus.specialize k
  obtain ⟨q, hq⟩ := chooseQ _ (mul_ne_zero h.lead (MvPolynomial.X_ne_zero i))
  have he := hq.avoids
  rw [map_mul] at he
  exact ⟨F, q, h, hq, right_ne_zero_of_mul he, hq.degree.trans h.degree.symm, validFiber k F _ q hq⟩

def exactDegree (k d : ℕ) : Prop :=
  ∃ (F : Polynomial (Params k)) (q : Index k → ℚ × ℚ),
    Relation k F ∧ Good k F (F.leadingCoeff * MvPolynomial.X (0,true)) q ∧
    (q 0).2 ≠ 0 ∧ Irreducible (fiberPolynomial k F q) ∧
    (fiberPolynomial k F q).natDegree = d

theorem degreeTest (k : ℕ) : exactDegree k (budget (k+3)) := by
  obtain ⟨F, q, h, hq, he, _, _⟩ := joint k (0,true)
  exact ⟨F, q, h, hq, by simpa [tupleEval] using he, hq.irreducible, hq.degree⟩

theorem lowAndLarger :
    exactDegree 0 1 ∧ exactDegree 1 4 ∧ exactDegree 2 11 ∧ exactDegree 5 56 :=
  ⟨degreeTest 0, degreeTest 1, degreeTest 2, degreeTest 5⟩

end Consumer
