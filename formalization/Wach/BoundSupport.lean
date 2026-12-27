import Wach.Bound
import Wach.LengthClear

noncomputable section
namespace Wach.Frame
variable {K : Type} [Field K] (P : Frame K 4)

def borderPair : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(1,2),(2,3),(3,0),(0,2),(1,3)]
def invalidPoint (i : Fin 6) := P.crossing (borderPair i).1 (borderPair i).2

theorem invalid_vertex (h : P.Proper) (i : Fin 4) :
    P.invalidPoint (i.castLE (by decide)) = P.v i := by
  have e : borderPair (i.castLE (by decide)) = (i,i+1) := by fin_cases i <;> rfl
  rw [invalidPoint,e]
  exact P.vertex_crossing h i

theorem border_neq (i : Fin 6) : (borderPair i).1 ≠ (borderPair i).2 := by
  fin_cases i <;> decide

theorem slack_invalid (h : P.Proper) (t : P.transverseRows) (i : Fin 6) (j : Fin 4) :
    P.slack (P.invalidPoint i) j = 0 ↔ j = (borderPair i).1 ∨ j = (borderPair i).2 := by
  obtain ⟨a,b⟩ := P.slack_inv (P.allDet h t (border_neq i)) 0 0
  refine ⟨?_, by rintro (rfl|rfl); exact a; exact b⟩
  intro e
  by_contra hj
  have adj (k : Fin 4) (hk : borderPair i = (k,k+1)) : False := by
    rw [hk] at a b hj
    have g : j = k+2 ∨ j = k+3 := by revert hj; fin_cases j <;> fin_cases k <;> decide
    rw [invalidPoint,hk] at e
    obtain ⟨m,n⟩ := P.noTriple h k _ a b
    exact g.elim (fun eq => m (eq ▸ e)) (fun eq => n (eq ▸ e))
  have opp (k : Fin 4) (hk : borderPair i = (k,k+2)) : False := by
    rw [hk] at hj
    have g : j = k+1 ∨ j = k+3 := by revert hj; fin_cases j <;> fin_cases k <;> decide
    rw [invalidPoint,hk] at e
    obtain ⟨m,n⟩ := P.opposite_units h k (t k)
    exact g.elim (fun eq => m (eq ▸ e)) (fun eq => n (eq ▸ e))
  fin_cases i
  · exact adj 0 rfl
  · exact adj 1 rfl
  · exact adj 2 rfl
  · exact adj 3 rfl
  · exact opp 0 rfl
  · exact opp 1 rfl

theorem invalid_injective (h : P.Proper) (t : P.transverseRows) :
    Function.Injective P.invalidPoint := by
  intro i j e
  have m : ∀ k : Fin 4, (k = (borderPair i).1 ∨ k = (borderPair i).2) ↔
      (k = (borderPair j).1 ∨ k = (borderPair j).2) := by
    intro k
    rw [← P.slack_invalid h t, ← P.slack_invalid h t, e]
  revert m
  fin_cases i <;> fin_cases j <;> decide

theorem invalid_iff (h : P.Proper) (t : P.transverseRows) (x : Pt K) :
    Double (P.slack x) ↔ ∃ i, P.invalidPoint i = x := by
  constructor
  · rintro ⟨i,j,hij,a,b⟩
    have : ∃ k, borderPair k = (i,j) ∨ borderPair k = (j,i) := by
      revert hij; fin_cases i <;> fin_cases j <;> decide
    obtain ⟨k,hk⟩ := this
    refine ⟨k,?_⟩
    have e := P.inv_slack (P.allDet h t (border_neq k)) x
    unfold invalidPoint crossing
    rcases hk with h'|h' <;> simp only [h',a,b] at * <;> exact e
  · rintro ⟨i,rfl⟩
    exact ⟨_,_,border_neq i,(P.slack_invalid h t i _).mpr (.inl rfl),
      (P.slack_invalid h t i _).mpr (.inr rfl)⟩

theorem eqForm_affine [CharZero K] (h : P.Proper) (w : Residues K) (x d : Pt K) :
    P.eqForm w (P.slack x) d = P.cleared w x d := by
  rw [eqForm,P.num_slack h,cleared,P.dA_eq h x d 0]
  rfl

theorem invalid_support [CharZero K] (h : P.Proper) (t : P.transverseRows)
    {w : Residues K} (a : active w) (x : Pt K) :
    (¬ P.Valid x) ∧ (∀ d, P.cleared w x d = 0) ↔ ∃ i, P.invalidPoint i = x := by
  rw [← P.invalid_iff h t,P.valid_iff]
  simp only [ne_eq,not_not,← P.eqForm_affine h]
  constructor
  · rintro ⟨f,g⟩
    rw [← P.num_slack h] at f
    obtain ⟨b,c⟩ := P.zero_boundary h t a _ g f
    exact c.elim (P.double_num h (fun i => (P.num_slack h x).trans (P.decomposeA h.1 x i)) b) id
  · intro d
    refine ⟨?_,P.double_zero w d⟩
    obtain ⟨i,j,_,hi,_⟩ := d
    rw [D,Finset.prod_eq_zero (Finset.mem_univ i) hi,mul_zero]
end Wach.Frame
