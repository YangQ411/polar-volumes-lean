import Extremal.Coord
import Point.Field

/-! Embedded fields in rational and integral frames, including the intrinsic height slice. -/
noncomputable section
namespace Toric
open PolarVolumes PolarVolumes.Area P3A Extremal RoundFour Matrix
open scoped IntermediateField Matrix
set_option maxHeartbeats 1800000

/-- Coordinates in the fixed effective torus lattice. -/
def reebField (b : E 3) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ (Set.range b)

theorem reebField_le {b : E 3} {K : IntermediateField ℚ ℝ} :
    reebField b ≤ K ↔ ∀ i, b i ∈ K := by
  rw [reebField, IntermediateField.adjoin_le_iff]
  exact Set.range_subset_iff

theorem coord_mem (b : E 3) (j : Fin 3) : b j ∈ reebField b :=
  (reebField_le (b := b)).mp le_rfl j

theorem isAlg_of_mem {K : IntermediateField ℚ ℝ} (h : FiniteDimensional ℚ K)
    {x : ℝ} (hx : x ∈ K) : IsAlgebraic ℚ x :=
  ((IsIntegral.of_finite ℚ (⟨x,hx⟩ : K)).map K.val).isAlgebraic

theorem rational_transform (b : E 3) (Q : Mat ℚ) :
    reebField (vecMul b (liftQ Q)) ≤ reebField b := by
  refine reebField_le.mpr fun j => ?_
  change (∑ i, b i * algebraMap ℚ ℝ (Q i j)) ∈ reebField b
  exact (reebField b).sum_mem fun i _ =>
    (reebField b).mul_mem (coord_mem b i) ((reebField b).algebraMap_mem _)

/-- All rational changes of coordinates having a rational inverse. -/
theorem rational_basis (b : E 3) (Q R : Mat ℚ) (h : Q * R = 1) :
    reebField (vecMul b (liftQ Q)) = reebField b := by
  apply le_antisymm (rational_transform b Q)
  have back := rational_transform (vecMul b (liftQ Q)) R
  rw [vecMul_vecMul] at back
  have e : liftQ Q * liftQ R = 1 := by unfold liftQ; rw [← map_mul,h,map_one]
  rwa [e, vecMul_one] at back

/-- In particular, changing an integral basis does not change the embedded subfield. -/
theorem integral_basis (b : E 3) (U V : Mat ℤ) (h : U * V = 1) :
    reebField (vecMul b ((Int.castRingHom ℝ).mapMatrix U)) = reebField b := by
  let f := (Int.castRingHom ℚ).mapMatrix (m := Fin 3)
  have e : f U * f V = 1 := by rw [← map_mul,h,map_one]
  have q : (Int.castRingHom ℝ).mapMatrix U = liftQ (f U) := by
    ext i j
    simp [f, liftQ]
  rw [q]
  exact rational_basis b _ _ e

/-- The normalized Reeb vector and the genuine point of its height slice
generate exactly the same subfield of the real numbers. -/
theorem slice_field {L : P6.Dual} (a : SliceFrame L) (b : E 3) (hb : L b = 3) :
    reebField b = jointField ((3:ℝ)⁻¹ • a.pt b) := by
  let z := (3:ℝ)⁻¹ • a.pt b
  apply le_antisymm
  · have eq : vecMul ![3*z 0,3*z 1,3] (liftQ a.Q) = b := a.reconstruct hb
    have h := rational_transform ![3*z 0,3*z 1,3] a.Q
    rw [eq] at h
    refine h.trans (reebField_le.mpr fun i => ?_)
    have h3 : (3:ℝ) ∈ jointField z := by exact_mod_cast (jointField z).natCast_mem 3
    fin_cases i
    · exact (jointField z).mul_mem h3 (coord_mem_jointField z 0)
    · exact (jointField z).mul_mem h3 (coord_mem_jointField z 1)
    · exact h3
  · have h : reebField (a.comp b) ≤ reebField b := by
      rw [SliceFrame.comp,a.invQ]
      exact rational_transform _ _
    apply jointField_le.mpr
    intro j
    have h3 : (3:ℝ) ∈ reebField b := by exact_mod_cast (reebField b).natCast_mem 3
    apply (reebField b).mul_mem ((reebField b).inv_mem h3)
    fin_cases j
    · exact reebField_le.mp h 0
    · exact reebField_le.mp h 1

end Toric
