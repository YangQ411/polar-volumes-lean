import Results.PlusQMetric
import Results.PlusOMetric
import Results.PentagonMetric
import Results.HexagonMetric
noncomputable section
namespace PolarVolumes.Plus
open Area Transverse Set Analytic Analytic.Patch Analytic.LinkIntegral Comparison Moment
open PentagonToric (Vec)
open Reduction.Patch (Coord)
open scoped ContDiff Topology Real Matrix Classical Manifold IntermediateField
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 850000

theorem historical : Occurs 6 2 3 := by
  obtain ⟨h,m,_,g,a,v⟩ := HexagonToric.msyVerdict
  exact occurs HexagonFan.fan HexagonToric.ray HexagonToric.nextIndex Reduction.hexagon
    Hexagon.covered ![1,3*chosenH.root]
    ⟨h.1,m,_,chosenH.seed.chart,chosenH.seed.hp,h.2.2,g,a,v.1⟩

theorem primitive : Occurs 5 3 11 := by
  obtain ⟨h,m,_,g,a,v⟩ := PentagonToric.msyVerdict
  exact occurs PentagonGeometry.fan PentagonToric.ray PentagonToric.nextIndex Reduction.pentagon
    Pentagon.covered chosenP.center
    ⟨h.1,m,_,chosenP.seed.chart,chosenP.seed.hp,h.2.2,g,a,v.1⟩

def ConstantAt (r : ℕ) : Prop :=
  ∃ d, ∀ k n, Occurs k r n → n = d

theorem rankTwo : Occurs 4 2 2 ∧ Occurs 6 2 3 ∧ ¬ ConstantAt 2 := by
  have q := Quadratic.closureRank.2.2.2.2
  refine ⟨q,historical,?_⟩
  rintro ⟨d,h⟩
  have e : 2 = (3:ℕ) := (h 4 2 q).trans (h 6 3 historical).symm
  contradiction

theorem rankThree : Occurs 5 3 8 ∧ Occurs 5 3 11 ∧ ¬ ConstantAt 3 := by
  have o := Octic.closureRank.2.2.2.2
  refine ⟨o,primitive,?_⟩
  rintro ⟨d,h⟩
  have e : 8 = (11:ℕ) := (h 5 8 o).trans (h 5 11 primitive).symm
  contradiction

/-- The first input is the complex cone dimension n. Here 2n - 1 = 5. -/
def FitsFive (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ k r d, Occurs k r d → d = f 3 r

theorem failsAtTwo (f : ℕ → ℕ → ℕ) :
    ¬ (∀ k d, Occurs k 2 d → d = f 3 2) :=
  fun h => rankTwo.2.2 ⟨f 3 2,h⟩

theorem failsAtThree (f : ℕ → ℕ → ℕ) :
    ¬ (∀ k d, Occurs k 3 d → d = f 3 3) :=
  fun h => rankThree.2.2 ⟨f 3 3,h⟩

theorem noDegreeLaw :
    (¬ ∃ f, FitsFive f) ∧
    (∀ f : ℕ → ℕ → ℕ, ¬ (∀ k d, Occurs k 2 d → d = f 3 2)) ∧
    (∀ f : ℕ → ℕ → ℕ, ¬ (∀ k d, Occurs k 3 d → d = f 3 3)) := by
  refine ⟨?_,failsAtTwo,failsAtThree⟩
  rintro ⟨f,h⟩
  exact failsAtTwo f (fun k d => h k 2 d)

theorem noVertexLaw :
    ¬ ∃ g : ℕ → ℕ → ℕ → ℕ, ∀ k r d, Occurs k r d → d = g 3 r k := by
  rintro ⟨g,h⟩
  have e : 8 = (11:ℕ) := (h 5 3 8 rankThree.1).trans (h 5 3 11 rankThree.2.1).symm
  contradiction

#print axioms rankTwo
#print axioms rankThree
#print axioms noDegreeLaw
#print axioms noVertexLaw
end PolarVolumes.Plus
