import Wach.R14_DEGREE_TWO

noncomputable section
namespace Wach
open Table
variable {K : Type*} [Field K] [CharZero K] (P : Frame K 4)

def Frame.hasParallel := det (P.w 0) (P.w 2)=0 ∨ det (P.w 1) (P.w 3)=0

def independentFit (u : Cells K) :=
  fill (row u/total u) (col u/total u) ((row u/total u)*(col u/total u))

theorem R14_PARALLEL (hi : P.Incident) (hk : ∀ i, P.k i ≠ 0) (hs : P.sense ≠ 0) :
    (P.ratio = 1 ↔ P.hasParallel) ∧
    (P.hasParallel → ∀ u, P.dataTest u ≠ 0 →
      (∀ p, openPoint P.ratio p ∧ crit P.ratio u p ↔ p=independentFit u) ∧
      ∀ x, P.paramCrit u x ↔ x=P.bary (independentFit u)) := by
  refine ⟨P.plucker hs hk,fun hp u hu => ?_⟩
  have hd := (P.plucker hs hk).mpr hp
  have g := (P.test_ok hk hu).1
  have e : ∀ p, openPoint P.ratio p ∧ crit P.ratio u p ↔ p=independentFit u := by
    rw [hd] at g ⊢
    exact degreeOne g
  refine ⟨e,fun x => ?_⟩
  rw [P.param_iff hi hk u hu]
  simp_rw [e]
  simp

end Wach
