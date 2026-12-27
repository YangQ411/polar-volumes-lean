import Wach.Local
import Wach.Transport
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Algebra

noncomputable section
namespace Wach
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

namespace Frame
variable (P : Frame K n)

theorem reg_dg (i : Fin n) (d : Pt K) :
    (fun x : P.U => P.dg x d i) ∈ P.parameterRing := by
  simp only [dg,div_eq_mul_inv]
  exact P.parameterRing.mul_mem (P.reg_const _ _) (P.reg_Linv i)

theorem reg_dA (hn : 3 ≤ n) (hk : ∀ i, P.k i ≠ 0) (d : Pt K) :
    (fun x : P.U => P.dA x d / P.A x) ∈ P.parameterRing := by
  have he : (fun x : P.U => P.dA x d / P.A x) =
      (fun x : P.U => ∑ i, P.prob x i * (total (P.dg x d) - P.dg x d i - P.dg x d (i+1))) :=
    funext fun x => P.dA_ratio hn hk x d x.property
  rw [he]
  have hs : (fun x : P.U => total (P.dg x d)) ∈ P.parameterRing :=
    P.reg_sum _ (fun i x => P.dg x d i) (fun i => P.reg_dg i d)
  exact P.reg_sum _ (fun i x => P.prob x i * (total (P.dg x d) - P.dg x d i - P.dg x d (i+1)))
    (fun i => P.parameterRing.mul_mem (P.reg_prob i)
      (P.parameterRing.sub_mem (P.parameterRing.sub_mem hs (P.reg_dg i d)) (P.reg_dg _ d)))

def modelCoefficient (u : Fin n → K) (d : Pt K) (x : P.U) : K :=
  score u (P.prob x) (P.dp x d)

def parameterCoefficient (u : Fin n → K) (d : Pt K) (x : P.U) : K :=
  P.weighted (dataWeights u) x d

theorem coefficient_eq (hn : 3 ≤ n) (hk : ∀ i, P.k i ≠ 0) (u : Fin n → K) :
    P.modelCoefficient u = P.parameterCoefficient u :=
  funext fun d => funext fun x => P.pullback hn hk u _ d x.property

theorem reg_weight (hn : 3 ≤ n) (hk : ∀ i, P.k i ≠ 0) (u : Fin n → K) (d : Pt K) :
    P.parameterCoefficient u d ∈ P.parameterRing := by
  exact P.parameterRing.sub_mem
    (P.parameterRing.mul_mem (P.reg_const _ (dataWeights u).1) (P.reg_dA hn hk d))
    (P.reg_sum _ (fun i x => (dataWeights u).2 i * P.dg x d i)
      fun i => P.parameterRing.mul_mem (P.reg_const _ _) (P.reg_dg i d))

end Frame

variable {X : Type*}

def evaluation (R : Subalgebra K (X → K)) (z : X) : R →+* K where
  toFun g := g.val z
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

local instance (R : Subalgebra K (X → K)) (z : X) : (RingHom.ker (evaluation R z)).IsPrime :=
  RingHom.ker_isPrime _

abbrev Stalk (R : Subalgebra K (X → K)) (z : X) :=
  Localization.AtPrime (RingHom.ker (evaluation R z))

def scoreIdeal (R : Subalgebra K (X → K)) (z : X) (f : Pt K → X → K) :
    Ideal (Stalk R z) :=
  Ideal.span {u | ∃ d, ∃ g : R, g.val = f d ∧ algebraMap R (Stalk R z) g = u}

abbrev quotientAux (T : Type*) [CommRing T] (I : Ideal T) := T ⧸ I

abbrev ScoreQuotient (R : Subalgebra K (X → K)) (z : X) (f : Pt K → X → K) :=
  quotientAux (Stalk R z) (scoreIdeal R z f)

theorem quotient_transport (R S : Subalgebra K (X → K)) (z : X)
    (f g : Pt K → X → K) (hrs : R = S) (hfg : f = g) :
    Nonempty (ScoreQuotient R z f ≃ₐ[K] ScoreQuotient S z g) ∧
    Module.finrank K (ScoreQuotient R z f) = Module.finrank K (ScoreQuotient S z g) := by
  subst S
  subst g
  exact ⟨⟨AlgEquiv.refl⟩,rfl⟩

end Wach
