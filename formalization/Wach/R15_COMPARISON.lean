import Wach.CommonOpen
import Wach.R15_EXCEPTIONAL

noncomputable section
namespace Wach
open MvPolynomial Frame Table Witness
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
namespace Frame
variable (P : Frame K 4)

def counted (w : Residues K) (m n : ℕ) : Prop :=
  P.allLocal w m ∧ P.BoundaryResult w ∧ Module.Finite K (P.validAlg w) ∧
  Module.finrank K (P.validAlg w) = n ∧ (P.validZeros w).encard = n ∧
  16 = 4 + 2*m + n

def distinctFour (w : Residues K) : Prop :=
  P.counted w 4 4 ∧ ∀ x ∈ P.validZeros w, P.simpleAt w x

theorem four_result (h : P.Proper) (t : P.transverseRows) (w : Residues K)
    (a : active w) (l : P.allLocal w 4) (b : P.fourTest w ≠ 0) : P.distinctFour w := by
  obtain ⟨f,n⟩ := P.rank_budget h t a l
  obtain ⟨c,s⟩ := P.chartCount h w b
  exact ⟨⟨l,P.boundary_result h t a,f,by omega,by simpa using c,rfl⟩,s⟩
end Frame

theorem R15_COMPARISON {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (φ : F →+* K) :
    (∃ Q : Frame F 4, Q.Genuine ∧ (Q.map φ).commonPolygon) ∧
    ∀ Q : Frame F 4, Q.Genuine →
      let P := Q.map φ
      P.commonPolygon →
      (eval (fun _ => 1) P.commonFree ≠ 0 ∧ ∃ y, eval y P.commonData ≠ 0) ∧
      P.distinctFour (1,fun _ => 1) ∧
      (∀ y, eval y P.commonFree ≠ 0 → P.distinctFour (freeCoords y)) ∧
      (∀ u, eval u P.commonData ≠ 0 →
        P.counted (dataWeights u) 5 2 ∧
        P.validZeros (dataWeights u) = {x | P.paramCrit u x} ∧
        {p | openPoint P.ratio p ∧ crit P.ratio u p}.encard = 2 ∧
        ∀ p, openPoint P.ratio p → crit P.ratio u p →
          (P.Valid (P.bary p) ∧ P.prob (P.bary p) = p) ∧
          ∀ v, tangent P.ratio p v → total v = 0 → row v = 0 → col v = 0 → v = 0) := by
  refine ⟨⟨W F,wGenuine,by rw [wMap]; exact commonSample⟩,?_⟩
  intro Q h P ht
  have hp : P.Proper := proper_map Q h φ
  have t := ht.1
  have non : ¬ Q.hasParallel := by
    have a : ∀ i : Fin 4, det (Q.w i) (Q.w (i+2)) ≠ 0 := by
      intro i e
      apply t i
      simpa [P,Frame.map,det] using congrArg φ e
    exact fun e => e.elim (a 0) (a 1)
  have b : Q.forecast = 2 := if_neg non
  obtain ⟨hu,dg⟩ := R14_CLASSIFICATION Q h φ
  refine ⟨P.bothOpen hp ht hu, P.four_result hp t _ polar_active
    (P.freeActual hp t _ free_witness) ht.2, ?_,?_⟩
  · intro y hy
    rw [commonFree_eval] at hy
    have a := free_active y (left_ne_zero_of_mul hy)
    exact P.four_result hp t _ a.1 (P.freeActual hp t _ a.2) (right_ne_zero_of_mul hy)
  · intro u hu'
    rw [commonData,map_mul,scorePoly_eval] at hu'
    have l := left_ne_zero_of_mul hu'
    have g := right_ne_zero_of_mul hu'
    obtain ⟨m,c⟩ := dg u g
    rw [b] at m c
    have e := P.param_eq hp u
    refine ⟨⟨P.dataActual hp t u l,P.boundary_result hp t (P.data_active u l),
        (P.data_budget hp t u l).1,(P.data_budget hp t u l).2,?_,rfl⟩,
        e,by simpa using m, ((R14_GENERIC Q h φ).2.2 u g).2⟩
    rw [e]
    exact c

end Wach
