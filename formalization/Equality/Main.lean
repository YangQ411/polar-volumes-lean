import Equality.Eval
import Equality.Algebra
import RoundTwo.BoundGeometry

/-! Both equality criteria on the original polygon domain. -/

noncomputable section
namespace RoundFour

open RoundTwo RoundTwo.Polygon PolarVolumes.Area PolarVolumes.Incidence
open Polynomial IntermediateField

variable {n : ℕ}

/-- Multiplication characteristic polynomial determined by the normalized
polygon data. Neither the minimizer nor the scalar is an argument. -/
def inputPolynomial (P : CData n) : Polynomial ℚ :=
  letI := (valid_bound P).1
  valuePoly (value P)

/-- The entire algebra, its distinguished element and the multiplication
polynomial are fixed before quantifying over the genuine minimum. -/
theorem polygon_equality {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    (∃! z, z ∈ interior (convexHull ℝ s) ∧
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z) ∧
    Nonempty (VertexCycle n (convexHull ℝ s)) ∧
    (∃ b ∈ interior (convexHull ℝ s), RationalPoint b) ∧
    ∀ T : VertexCycle n (convexHull ℝ s),
      ∀ b ∈ interior (convexHull ℝ s), RationalPoint b →
        (∃ P : CData n, Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T.polygon b) ∧
        ∀ P : CData n, Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T.polygon b →
          FiniteDimensional ℚ (Valid P) ∧ Module.finrank ℚ (Valid P) ≤ budget n ∧
          value P * project P (Cyclic.D P.a) = project P (Cyclic.N P.σ P.a P.apex) ∧
          ∀ z ∈ interior (convexHull ℝ s),
            IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z →
            let V := Minimum.area (convexHull ℝ s) z
            let d := Module.finrank ℚ ℚ⟮V⟯
            let F := inputPolynomial P
            evalAt (xy (z-b)) (Cyclic.N P.σ P.a P.apex) ≠ 0 ∧
            evalAt (xy (z-b)) (Cyclic.D P.a) ≠ 0 ∧
            (∀ j, evalAt (xy (z-b)) (Cyclic.F P.σ P.a P.apex j) = 0) ∧
            ∃ e : Valid P →ₐ[ℚ] ℝ, (∀ p, e (project P p) = evalAt (xy (z-b)) p) ∧
              e (value P) = V ∧
              (d ≤ Module.finrank ℚ (Algebra.adjoin ℚ {value P}) ∧
                Module.finrank ℚ (Algebra.adjoin ℚ {value P}) ≤ Module.finrank ℚ (Valid P)) ∧
              (d ≤ Module.finrank ℚ e.range ∧
                Module.finrank ℚ e.range ≤ Module.finrank ℚ (Valid P)) ∧
              F.Monic ∧ F ≠ 0 ∧ F.natDegree = Module.finrank ℚ (Valid P) ∧
              F.natDegree ≤ budget n ∧ aeval (value P) F = 0 ∧ aeval V F = 0 ∧
              FiniteDimensional ℚ ℚ⟮V⟯ ∧ d = (minpoly ℚ V).natDegree ∧ minpoly ℚ V ∣ F ∧
              (d = budget n ↔ Module.finrank ℚ (Valid P) = budget n ∧
                IsField (Valid P) ∧ Algebra.adjoin ℚ {value P} = ⊤) ∧
              (d = budget n ↔ F.natDegree = budget n ∧ Irreducible F) := by
  obtain ⟨ht, ho, h⟩ := polygon_bound hs hq hd hn count
  refine ⟨(Bound.geometric hs hq hd hn count).1, ht, ho, ?_⟩
  intro T b hb hr
  obtain ⟨hp, hP⟩ := h T b hb hr
  refine ⟨hp, ?_⟩
  intro P ea
  obtain ⟨_, hfin, hle⟩ := hP P ea
  refine ⟨hfin, hle, value_mul_D P, ?_⟩
  intro z hz hm
  obtain ⟨hnz, hdz, hf, e, he, hv⟩ := T.minimum_eval P b hb ea z hz hm
  refine ⟨hnz, hdz, hf, e, he, hv, ?_⟩
  let := hfin
  obtain ⟨h1, h2⟩ := value_bounds e (value P)
  obtain ⟨hmn, hne, heq, ha, hv'⟩ := value_constraints e (value P)
  have hint : IsIntegral ℚ (e (value P)) := ⟨_, hmn, hv'⟩
  have hmp := minpoly.dvd ℚ (e (value P)) hv'
  have hs' := value_structural e (value P) hle
  have ha' := value_arithmetic e (value P) hle
  rw [hv] at h1 h2 hv' hs' ha' hint hmp
  exact ⟨h1, h2, hmn, hne, heq, heq.trans_le hle, ha, hv',
    IntermediateField.adjoin.finiteDimensional hint, IntermediateField.adjoin.finrank hint,
    hmp, hs', ha'⟩

end RoundFour
