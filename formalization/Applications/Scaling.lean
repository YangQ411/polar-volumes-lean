import RoundTwo.Triangle
import RoundTwo.Quadrilateral
import RoundTwo.Pentagon
import RoundTwo.Transfer
import RoundTwo.Scalar

/-! Replacing ordinary minimum by any nonzero rational multiple preserves the entire spectrum. -/
noncomputable section
namespace ConsumerX
open RoundTwo RoundTwo.Gen PolarVolumes.Incidence PolarVolumes.Area IntermediateField

set_option maxHeartbeats 2000000

def scaled (n : ℕ) (c : ℚ) : Set ℕ :=
  {d | ∃ s : Set Plane, s.Finite ∧ (∀ x ∈ s, ∀ i, ∃ a : ℤ, (a : ℝ) = x i) ∧
    (interior (convexHull ℝ s)).Nonempty ∧
    Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ) ∧
    ∃ z ∈ interior (convexHull ℝ s),
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z ∧
      Module.finrank ℚ ℚ⟮algebraMap ℚ ℝ c * Minimum.area (convexHull ℝ s) z⟯ = d}

theorem two_scalars {K : Type*} [Field K] [Algebra ℚ K]
    (v : K) {c t : ℚ} (hc : c ≠ 0) (ht : t ≠ 0) :
    ℚ⟮algebraMap ℚ K c * v⟯ = ℚ⟮algebraMap ℚ K t * v⟯ ∧
    (IsAlgebraic ℚ (algebraMap ℚ K c * v) ↔ IsAlgebraic ℚ (algebraMap ℚ K t * v)) := by
  obtain ⟨a,_,b⟩ := Transfer.rescale v c hc
  obtain ⟨d,_,e⟩ := Transfer.rescale v t ht
  exact ⟨a.symm.trans d,b.symm.trans e⟩

theorem spectrum (n : ℕ) {c : ℚ} (hc : c ≠ 0) :
    scaled n c = Sharpness.degrees n := by
  ext d
  constructor
  · rintro ⟨s,hs,hi,ho,he,z,hz,hm,hd⟩
    exact ⟨s,hs,hi,ho,he,z,hz,hm,(Transfer.rescale _ c hc).2.1.trans hd⟩
  · rintro ⟨s,hs,hi,ho,he,z,hz,hm,hd⟩
    exact ⟨s,hs,hi,ho,he,z,hz,hm,(Transfer.rescale _ c hc).2.1.symm.trans hd⟩

theorem maxima {c : ℚ} (hc : c ≠ 0) :
    IsGreatest (scaled 3 c) 1 ∧ IsGreatest (scaled 4 c) 4 ∧ IsGreatest (scaled 5 c) 11 := by
  rw [spectrum 3 hc,spectrum 4 hc,spectrum 5 hc]
  exact ⟨Triangle.R9a_TRI.1,Quadrilateral.R9a_QUAD.1,Pentagon.R9a_PENT.1⟩

theorem strict_failure :
    5 ∉ scaled 4 (2/27) ∧ 12 ∉ scaled 5 2 ∧ 2 ∉ scaled 3 (-1) := by
  exact ⟨fun h => (by decide : ¬ (5:ℕ) ≤ 4) ((maxima (c := 2/27) (by norm_num)).2.1.2 h),
    fun h => (by decide : ¬ (12:ℕ) ≤ 11) ((maxima (c := 2) (by norm_num)).2.2.2 h),
    fun h => (by decide : ¬ (2:ℕ) ≤ 1) ((maxima (c := -1) (by norm_num)).1.2 h)⟩

theorem generic_comparison (n : ℕ) (hn : n ≤ 2) :
    IsGreatest (Sharpness.degrees (n+3)) (Nat.card (Set.range (EField.value n))) := by
  let _ : IsDomain (Coord (σ n) ℚ) := (incidenceIrreducibility n ℚ).1
  let _ : CharZero (Coord (σ n) ℚ) := charZero_of_injective_algebraMap (algebraMap ℚ (Coord (σ n) ℚ)).injective
  obtain ⟨alg,h⟩ := Scalar.R7_SCALAR n
  rw [h.valueCount]
  interval_cases n
  · exact Triangle.R9a_TRI.1
  · exact Quadrilateral.R9a_QUAD.1
  · exact Pentagon.R9a_PENT.1

#print axioms two_scalars
#print axioms spectrum
#print axioms maxima
#print axioms strict_failure
#print axioms generic_comparison
end ConsumerX
