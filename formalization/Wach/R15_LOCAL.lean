import Mathlib.Algebra.CharZero.Infinite
import Wach.LengthActual

noncomputable section
namespace Wach
open MvPolynomial Frame
variable {K : Type*} [Field K] [CharZero K]
namespace Frame
variable (P : Frame K 4)

theorem adjacentActual (h : P.Proper) (w : Residues K) (i : Fin 4)
    (ha : w.2 i ≠ 0) (hb : w.2 (i+1) ≠ 0) :
    P.localLength w (P.v i) 1 := by
  have hd := P.neighbor_det h i
  apply P.actual h w (k := i+2) (Or.inl ⟨rfl,rfl⟩) hd 1 _ (h.1 i).1 (h.1 i).2
  obtain ⟨a,b⟩ := P.noTriple h i _ (h.1 i).1 (h.1 i).2
  apply Length.System.adjacentAt _ (P.lin_origin hd) <;>
    simp [localPair,P.vertex_crossing h,a,b,ha,hb,(P.coefficients_ne h i).2]

theorem oppositeActual (h : P.Proper) (w : Residues K) (i : Fin 4)
    (hd : det (P.w i) (P.w (i+2)) ≠ 0) (ha : w.2 i ≠ 0)
    (hb : w.2 (i+2) ≠ 0) (hq : w.1 ≠ 0) :
    (w.1 ≠ w.2 i + w.2 (i+2) → P.localLength w (P.crossing i (i+2)) 4) ∧
    (w.1 = w.2 i + w.2 (i+2) → (P.oppositePair w i).test ≠ 0 →
      P.localLength w (P.crossing i (i+2)) 5) := by
  obtain ⟨hn,hA,hC⟩ := P.opposite_coeff w i hd
  obtain ⟨ht,hw⟩ := P.opposite_units h i hd
  obtain ⟨a,b⟩ := P.coefficients_ne h i
  obtain ⟨hu,hv⟩ := P.slack_inv hd 0 0
  have l := (P.oppositePair w i).oppositeAt (P.lin_origin hd) hn ht hw ha hb
    (hA ▸ a) (hC ▸ b) hq
  have act := fun n => P.actual h w (k := i+1) (Or.inr ⟨rfl,rfl⟩) hd n _ hu hv
  exact ⟨fun e => act 4 (l.1 e),fun e f => act 5 (l.2 e f)⟩

def allLocal (w : Residues K) (m : ℕ) :=
  ∀ i : Fin 4, P.localLength w (P.v i) 1 ∧ P.localLength w (P.crossing i (i+2)) m

theorem freeActual (h : P.Proper) (hd : ∀ i, det (P.w i) (P.w (i+2)) ≠ 0)
    (w : Residues K) (hw : scalarTest w ≠ 0) : P.allLocal w 4 := by
  intro i
  unfold scalarTest at hw
  obtain ⟨hq,hw⟩ := mul_ne_zero_iff.mp hw
  have hb (j) := mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hw j (Finset.mem_univ j))
  exact ⟨P.adjacentActual h w i (hb i).1 (hb (i+1)).1,
    (P.oppositeActual h w i (hd i) (hb i).1 (hb (i+2)).1 hq).1 (sub_ne_zero.mp (hb i).2)⟩

theorem dataActual (h : P.Proper) (hd : ∀ i, det (P.w i) (P.w (i+2)) ≠ 0)
    (y : Fin 4 → K) (hy : eval y P.localDataPoly ≠ 0) : P.allLocal (dataWeights y) 5 := by
  intro i
  rw [P.evalLocal] at hy
  obtain ⟨hq,hw⟩ := mul_ne_zero_iff.mp hy
  have hb (j) := mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hw j (Finset.mem_univ j))
  exact ⟨P.adjacentActual h _ i (hb i).1 (hb (i+1)).1,
    (P.oppositeActual h _ i (hd i) (hb i).1 (hb (i+2)).1 hq).2 (resonantWeight y i) (hb i).2⟩

theorem nonemptyFree (B : MvPolynomial (Fin 5) K) (hB : B ≠ 0) :
    ∃ y, eval y (freePoly K) ≠ 0 ∧ eval y B ≠ 0 := by
  have hn : freePoly K ≠ 0 := by
    intro hz
    apply free_witness (K := K)
    have e := free_eval (fun _ => (1 : K))
    rw [hz,map_zero] at e
    exact e.symm
  by_contra! e
  apply mul_ne_zero hn hB
  apply MvPolynomial.funext
  intro y
  rw [map_zero,map_mul]
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (e y))

end Frame

/-- Actual Cartesian cleared equations, centered at each of the six crossings.
The opens in the two parameter spaces meet every further principal dense open. -/
theorem R15_LOCAL {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (Q : Frame F 4) (h : Q.Genuine) (φ : F →+* K)
    (hd : ∀ i : Fin 4, det (Q.w i) (Q.w (i+2)) ≠ 0) :
    let P := Q.map φ
    P.allLocal (1,fun _ => 1) 4 ∧
    (∀ B : MvPolynomial (Fin 5) K, B ≠ 0 → ∃ y, eval y (freePoly K) ≠ 0 ∧ eval y B ≠ 0) ∧
    (∀ y, eval y (freePoly K) ≠ 0 → P.allLocal (freeCoords y) 4) ∧
    (∀ B : MvPolynomial (Fin 4) K, B ≠ 0 → ∃ y, eval y P.localDataPoly ≠ 0 ∧ eval y B ≠ 0) ∧
    (∀ y, eval y P.localDataPoly ≠ 0 → P.allLocal (dataWeights y) 5) ∧
    (∀ y, eval y P.localDataPoly =
      (dataWeights y).1 * ∏ i, (dataWeights y).2 i * (P.oppositePair (dataWeights y) i).test) ∧
    (∀ w : Residues K, ∀ i : Fin 4, w.2 i ≠ 0 → w.2 (i+2) ≠ 0 → w.1 ≠ 0 →
      (w.1 ≠ w.2 i + w.2 (i+2) → P.localLength w (P.crossing i (i+2)) 4) ∧
      (w.1 = w.2 i + w.2 (i+2) → (P.oppositePair w i).test ≠ 0 →
        P.localLength w (P.crossing i (i+2)) 5)) := by
  intro P
  have hp : P.Proper := proper_map Q h φ
  have he (i : Fin 4) : det (P.w i) (P.w (i+2)) ≠ 0 := by
    have e := (map_ne_zero_iff φ φ.injective).mpr (hd i)
    simpa [P,Frame.map,det] using e
  exact ⟨P.freeActual hp he _ free_witness, nonemptyFree,
    fun y hy => P.freeActual hp he _ (by rw [← free_eval]; exact hy),
    P.localData_ne hp he, P.dataActual hp he, P.evalLocal,
    fun w i => P.oppositeActual hp w i (he i)⟩

end Wach