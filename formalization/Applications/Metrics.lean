import Results.PlusAll

/-! External client. Extract a measured metric and its generic orbit tori.
Test the laws both by exhibiting counterexamples and by applying the exported negations. -/
noncomputable section
namespace PolarVolumes.RoundOneClient
open Area Transverse Set Analytic Analytic.Patch Analytic.LinkIntegral Comparison Moment
open PentagonToric (Vec)
open Reduction.Patch (Coord)
open Dynamics MeasureTheory Plus
open scoped Real IntermediateField
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 850000

/-- Keep the diagram, the realized chart data, its Reeb flow and its measured degree together.
The three indices are extreme point count, generic rank and degree in that order. -/
def Measured (k r d : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nonempty J)
    (G : Fan J) (v : J → Vec) (_ : ChartedSpace Coord (Reduction.Link v))
    (_ : ChartedSpace M (Reduction.Punctured v)) (next : J → J)
    (split : Reduction.Splitting v) (cov : Covering v) (z : Plane)
    (S : Solution (interior (body v z))) (c : ChartConclusion v z S)
    (hp : ReebSlice.positive v (direction z)) (ν : Measure (Section.level c.choose)),
    (G.body.extremePoints ℝ).ncard = k ∧ Diagram.LatticeCone G v next split ∧
    PolarMinimum G z ∧ SasakiEinstein c cov hp split next ∧ GeometricMinimum c cov hp ∧
    ActualRank c cov hp r ∧ IsOpen (principal c) ∧ Dense (principal c) ∧
    (∀ l ∈ principal c, TorusModel r
      (closure (range fun s => orbit c.choose c.choose_spec.2.1 z s l))) ∧
    RiemannianMeasure c cov hp ν ∧
    (ν univ).toReal / π^3 = 2 * G.polarArea z / 27 ∧
    IsIntegral ℚ ((ν univ).toReal / π^3) ∧
    Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = d

theorem extract {k r d : ℕ} (h : Occurs k r d) : Measured k r d := by
  obtain ⟨J, fj, dj, nj, G, v, cl, cp, nxt, split, cov, z, hk, hl, hm, S, c, hp,
    he, hg, ha, ν, hv, _⟩ := h
  obtain ⟨hν, _, _, hs, _, _, _, _, _, hρ, _, _, hi, hd⟩ := hv
  have eq : MetricRatio c ν = (ν univ).toReal / π^3 := by
    unfold MetricRatio
    rw [hs]
  rw [eq] at hρ hi hd
  have ho := ha.2.2.2.2.2
  exact ⟨J, fj, dj, nj, G, v, cl, cp, nxt, split, cov, z, S, c, hp, ν, hk, hl, hm,
    he, hg, ha, ho.1, ho.2.1, fun l hl' => (ho.2.2.1 l hl').2, hν.2.1, hρ, hi, hd⟩

theorem quadratic : Measured 4 2 2 := extract rankTwo.1
theorem cubic : Measured 6 2 3 := extract rankTwo.2.1
theorem octic : Measured 5 3 8 := extract rankThree.1
theorem degreeEleven : Measured 5 3 11 := extract rankThree.2.1

/-- Exhibit a measured counterexample to each proposed output on the rank two stratum. -/
theorem mismatchTwo (a : ℕ) : ∃ k d, Measured k 2 d ∧ d ≠ a := by
  by_cases h : 2 = a
  · subst a
    exact ⟨6, 3, cubic, by decide⟩
  · exact ⟨4, 2, quadratic, h⟩

/-- The second test preserves the number of extreme vertices too. -/
theorem mismatchThree (a : ℕ) : ∃ d, Measured 5 3 d ∧ d ≠ a := by
  by_cases h : 8 = a
  · subst a
    exact ⟨11, degreeEleven, by decide⟩
  · exact ⟨8, octic, h⟩

theorem everyFunction (f : ℕ × ℕ → ℕ) :
    (∃ k d, Measured k 2 d ∧ d ≠ f (3, 2)) ∧
    (∃ d, Measured 5 3 d ∧ d ≠ f (3, 3)) :=
  ⟨mismatchTwo _, mismatchThree _⟩

theorem everyVertexFunction (g : ℕ × ℕ × ℕ → ℕ) :
    ∃ d, Measured 5 3 d ∧ d ≠ g (3, 3, 5) := mismatchThree _

/-- Check the impossibility exports independently of the explicit case splits. -/
theorem degreeLawRejected (f : ℕ × ℕ → ℕ) :
    ¬ (∀ k r d, Measured k r d → d = f (3, r)) := by
  intro h
  exact noDegreeLaw.1 ⟨fun n r => f (n, r), fun k r d m => h k r d (extract m)⟩

theorem vertexLawRejected (g : ℕ × ℕ × ℕ → ℕ) :
    ¬ (∀ k r d, Measured k r d → d = g (3, r, k)) := by
  intro h
  exact noVertexLaw ⟨fun n r k => g (n, r, k), fun k r d m => h k r d (extract m)⟩

#print Measured
#check extract
#check quadratic
#check cubic
#check octic
#check degreeEleven
#check mismatchTwo
#check mismatchThree
#check everyFunction
#check everyVertexFunction
#check degreeLawRejected
#check vertexLawRejected
#print axioms extract
#print axioms quadratic
#print axioms cubic
#print axioms octic
#print axioms degreeEleven
#print axioms mismatchTwo
#print axioms mismatchThree
#print axioms everyFunction
#print axioms everyVertexFunction
#print axioms degreeLawRejected
#print axioms vertexLawRejected
end PolarVolumes.RoundOneClient
