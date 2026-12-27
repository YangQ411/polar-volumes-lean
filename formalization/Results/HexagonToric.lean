import Results.HexagonExact
import Results.PentagonToric
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases

namespace PolarVolumes.HexagonToric

open PolarVolumes.HexagonExact IntermediateField
open PolarVolumes.PentagonToric (det Vec)

def ray : Fin 6 → Vec
  | 0 => (1,3,1)
  | 1 => (0,2,1)
  | 2 => (0,1,1)
  | 3 => (1,0,1)
  | 4 => (2,0,1)
  | 5 => (2,1,1)

def completion : Fin 6 → Vec
  | 0 => (-3,-4,0)
  | 1 => (1,-4,0)
  | 2 => (-3,4,0)
  | 3 => (-4,1,0)
  | 4 => (-1,-4,0)
  | 5 => (-2,3,0)

def nextIndex (i : Fin 6) : Fin 6 := ⟨(i.val+1)%6, Nat.mod_lt _ (by decide)⟩

theorem height_one : ∀ i, (ray i).2.2 = 1 := by decide

theorem full_basis_det : det (ray 0) (ray 1) (ray 2) = 1 := by decide

theorem adjacent_basis_det :
    ∀ i, det (ray i) (ray (nextIndex i)) (completion i) = 1 := by decide

def slack (i j : Fin 6) : Int :=
  det (ray i) (ray (nextIndex i)) (ray j)

theorem supports : ∀ i j : Fin 6,
    if j = i ∨ j = nextIndex i then slack i j = 0 else 0 < slack i j := by decide

theorem irrationalRoot (t : ℝ) (ht : poly t = 0) (a : ℚ) : t ≠ (a:ℝ) := by
  intro h
  have he : Module.finrank ℚ ℚ⟮t⟯ = 1 := finrank_adjoin_simple_eq_one_iff.mpr (by
    rw [h]
    exact IntermediateField.algebraMap_mem _ a)
  rw [rootDegree t ht] at he
  contradiction

/-- Arithmetic rank for the proposed height-first coordinates. -/
theorem spanRank (t : ℝ) (ht : poly t = 0) :
    Module.finrank ℚ (Submodule.span ℚ ({3,3,9*t} : Set ℝ)) = 2 := by
  let v : Fin 2 → ℝ := ![9*t,3]
  have li : LinearIndependent ℚ v := by
    rw [linearIndependent_fin2]
    refine ⟨by norm_num [v],?_⟩
    intro a ha
    change a • (3:ℝ) = 9*t at ha
    rw [Algebra.smul_def] at ha
    apply irrationalRoot t ht (a/3)
    push_cast
    change (a:ℝ) * 3 = 9*t at ha
    linarith
  have he : ({3,3,9*t} : Set ℝ) = Set.range v := by
    ext x
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨1,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [v]
  rw [he,finrank_span_eq_card li,Fintype.card_fin]

theorem ratioDegree (t : ℝ) (ht : poly t = 0) :
    Module.finrank ℚ ℚ⟮2*value t/27⟯ = 3 := by
  rw [show 2*value t/27 = value t * algebraMap ℚ ℝ (2/27) by norm_num; ring,
      adjoin_simple_mul_algebraMap _ _ (by norm_num), valueDegree t ht]

theorem arithmeticDiscrepancy (t : ℝ) (ht : poly t = 0) :
    Module.finrank ℚ ℚ⟮2*value t/27⟯ ≠
      2 ^ (Module.finrank ℚ (Submodule.span ℚ ({3,3,9*t} : Set ℝ)) - 1) := by
  rw [ratioDegree t ht,spanRank t ht]
  decide

end PolarVolumes.HexagonToric
