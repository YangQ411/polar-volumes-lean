import Wach.R13_WEIGHTS
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Adjoin.Basic

noncomputable section
namespace Wach
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

namespace Frame
variable (P : Frame K n)
abbrev U := {x // P.Valid x}

def den (x : P.U) := (P.A x * P.D x)⁻¹

def parameterRing : Subalgebra K (P.U → K) :=
  Algebra.adjoin K {fun x : P.U => x.val.1, fun x : P.U => x.val.2, P.den}

/-- After reindexing by the chart equivalence the model coordinate functions
are evaluated on U. The last generator inverts AD at the barycentric point. -/
def modelRing : Subalgebra K (P.U → K) :=
  Algebra.adjoin K (insert (fun x : P.U => (P.A (P.bary (P.prob x)) * P.D (P.bary (P.prob x)))⁻¹)
    (Set.range (fun i => fun x : P.U => P.prob x i)))

theorem reg_const (R : Subalgebra K (P.U → K)) (a : K) :
    (fun _ : P.U => a) ∈ R := R.algebraMap_mem a

theorem reg_x : (fun x : P.U => x.val.1) ∈ P.parameterRing :=
  Algebra.subset_adjoin (by simp)

theorem reg_y : (fun x : P.U => x.val.2) ∈ P.parameterRing :=
  Algebra.subset_adjoin (by simp)

theorem reg_slack (i : Fin n) : (fun x : P.U => P.slack x i) ∈ P.parameterRing :=
  P.parameterRing.add_mem (P.reg_const _ _) (P.parameterRing.add_mem
    (P.parameterRing.mul_mem (P.reg_const _ _) P.reg_x)
    (P.parameterRing.mul_mem (P.reg_const _ _) P.reg_y))

theorem reg_prod (s : Finset (Fin n)) :
    (fun x : P.U => ∏ j ∈ s, P.slack x j) ∈ P.parameterRing := by
  have e : (fun x : P.U => ∏ j ∈ s, P.slack x j) =
      ∏ j ∈ s, (fun x : P.U => P.slack x j) := by ext; simp
  rw [e]
  exact Subalgebra.prod_mem _ (fun i _ => P.reg_slack i)

theorem reg_Ai (i : Fin n) : (fun x : P.U => P.Ai x i) ∈ P.parameterRing :=
  P.parameterRing.mul_mem (P.reg_const _ _) (P.reg_prod _)

theorem reg_sum (R : Subalgebra K (P.U → K)) (g : Fin n → P.U → K)
    (h : ∀ i, g i ∈ R) : (fun x : P.U => ∑ i, g i x) ∈ R := by
  have e : (fun x : P.U => ∑ i, g i x) = ∑ i, g i := by ext; simp
  rw [e]
  exact Subalgebra.sum_mem _ (fun i _ => h i)

theorem reg_A : (fun x : P.U => P.A x) ∈ P.parameterRing :=
  P.reg_sum _ _ P.reg_Ai

theorem reg_Ainv : (fun x : P.U => (P.A x)⁻¹) ∈ P.parameterRing := by
  have h : P.den ∈ P.parameterRing := Algebra.subset_adjoin (by simp)
  have e : (fun x : P.U => (P.A x)⁻¹) =
      (fun x : P.U => P.D x) * P.den := by
    ext x
    have hd := (P.valid_iff x).mp x.property
    have := right_ne_zero_of_mul hd
    simp only [Pi.mul_apply,den]
    field_simp
  rw [e]
  exact P.parameterRing.mul_mem (P.reg_prod _) h

theorem reg_Linv (i : Fin n) : (fun x : P.U => (P.slack x i)⁻¹) ∈ P.parameterRing := by
  have h : P.den ∈ P.parameterRing := Algebra.subset_adjoin (by simp)
  have e : (fun x : P.U => (P.slack x i)⁻¹) =
      (fun x : P.U => P.omitD x i) * (fun x : P.U => P.A x) * P.den := by
    ext x
    have hd : P.omitD x i * P.slack x i = P.D x :=
      Finset.prod_erase_mul _ _ (Finset.mem_univ i)
    have hz := (P.valid_iff x).mp x.property
    have := x.property.1 i
    simp only [Pi.mul_apply,den]
    field_simp
    rw [mul_comm (P.slack x i),hd,mul_comm (P.D x),div_self hz]
  rw [e]
  exact P.parameterRing.mul_mem (P.parameterRing.mul_mem (P.reg_prod _) P.reg_A) h

theorem reg_prob (i : Fin n) : (fun x : P.U => P.prob x i) ∈ P.parameterRing := by
  simp only [prob,div_eq_mul_inv]
  exact P.parameterRing.mul_mem (P.reg_Ai _) P.reg_Ainv

theorem rings_eq (hn : 3 ≤ n) (hi : P.Incident) : P.modelRing = P.parameterRing := by
  have e : (fun x : P.U => (P.A (P.bary (P.prob x)) * P.D (P.bary (P.prob x)))⁻¹) = P.den :=
    funext fun x => by rw [P.precision hn hi x x.property.2]; rfl
  have hp (i : Fin n) : (fun x : P.U => P.prob x i) ∈ P.modelRing :=
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  have hd : P.den ∈ P.modelRing := by
    rw [← e]
    exact Algebra.subset_adjoin (Set.mem_insert ..)
  apply le_antisymm
  · unfold modelRing
    rw [e]
    apply Algebra.adjoin_le
    rintro g (rfl|⟨i,rfl⟩)
    · exact Algebra.subset_adjoin (by simp)
    · exact P.reg_prob i
  · unfold parameterRing
    apply Algebra.adjoin_le
    have hh (v : Pt K → K) (hv : ∀ p, v (P.bary p) = ∑ i, p i * v (P.v i)) :
        (fun x : P.U => v x.val) ∈ P.modelRing := by
      have g : (fun x : P.U => v x.val) =
          (fun x : P.U => ∑ i, P.prob x i * v (P.v i)) := by
        ext x
        rw [← hv,P.precision hn hi x x.property.2]
      rw [g]
      exact P.reg_sum _ (fun i x => P.prob x i * v (P.v i))
        fun i => P.modelRing.mul_mem (hp i) (P.reg_const _ _)
    rintro g (rfl|rfl|g)
    · exact hh Prod.fst (fun _ => rfl)
    · exact hh Prod.snd (fun _ => rfl)
    · exact (Set.mem_singleton_iff.mp g).symm ▸ hd

end Frame
end Wach
