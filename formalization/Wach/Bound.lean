import Wach.LengthChart
import Wach.R13_WEIGHTS

noncomputable section
namespace Wach.Frame
variable {K : Type} [Field K] (P : Frame K 4)

def transverseRows : Prop := ∀ i : Fin 4, det (P.w i) (P.w (i+2)) ≠ 0
def active (w : Residues K) := w.1 ≠ 0 ∧ (∀ i, w.2 i ≠ 0) ∧ w.1 ≠ ∑ i, w.2 i
def linNum (L : Fin 4 → K) := P.alpha 0 * L 0 + P.beta 0 * L 2
def slope (d : Pt K) := P.linNum (fun i => dot (P.w i) d)
def eqForm (w : Residues K) (L : Fin 4 → K) (d : Pt K) :=
  w.1 * (∏ i, L i) * P.slope d -
  P.linNum L * ∑ i, w.2 i * (∏ j ∈ Finset.univ.erase i, L j) * dot (P.w i) d

def Double (L : Fin 4 → K) := ∃ i j, i ≠ j ∧ L i = 0 ∧ L j = 0

theorem allDet (h : P.Proper) (t : P.transverseRows) {i j : Fin 4} (hne : i ≠ j) :
    det (P.w i) (P.w j) ≠ 0 := by
  have : j = i+1 ∨ j = i+2 ∨ i = j+1 := by revert hne; fin_cases i <;> fin_cases j <;> decide
  rcases this with rfl|rfl|rfl
  · exact P.neighbor_det h i
  · exact t i
  · intro e
    apply P.neighbor_det h j
    unfold det at *
    linear_combination -e

theorem dot_zero_pair {a b x : Pt K} (hn : det a b ≠ 0)
    (ha : dot a x = 0) (hb : dot b x = 0) : x = (0,0) := by
  apply Prod.ext <;> apply mul_left_cancel₀ hn <;> dsimp only <;> unfold dot at ha hb <;> unfold det
  · linear_combination b.2 * ha - a.2 * hb
  · linear_combination a.1 * hb - b.1 * ha

theorem row_nonzero (h : P.Proper) (i : Fin 4) : ∃ d, dot (P.w i) d ≠ 0 :=
  ⟨((P.w (i+1)).2,-(P.w (i+1)).1), by simpa [dot,det,sub_eq_add_neg] using P.neighbor_det h i⟩

theorem slope_nonzero (h : P.Proper) (t : P.transverseRows) :
    ∃ d, P.slope d ≠ 0 := by
  refine ⟨((P.w 2).2,-(P.w 2).1),?_⟩
  have e : det (P.w 0) (P.w 2) ≠ 0 := t 0
  convert mul_ne_zero (P.coefficients_ne h 0).1 e using 1
  unfold slope linNum dot det
  ring

theorem eqForm_coord (w : Residues K) (L : Fin 4 → K) (d : Pt K) :
    P.eqForm w L d = d.1 * P.eqForm w L (1,0) + d.2 * P.eqForm w L (0,1) := by
  simp only [eqForm,slope,linNum,dot,Fin.sum_univ_four]
  ring

theorem zero_single (h : P.Proper) {w : Residues K} (a : active w)
    (L : Fin 4 → K) (he : ∀ d, P.eqForm w L d = 0)
    (hs : ∏ i, L i = 0) : P.linNum L = 0 ∨ Double L := by
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hs
  by_cases hh : ∃ j, i ≠ j ∧ L j = 0
  · obtain ⟨j,hij,hj⟩ := hh
    exact .inr ⟨i,j,hij,hi,hj⟩
  left
  obtain ⟨d,hd⟩ := P.row_nonzero h i
  have e := he d
  rw [eqForm,hs,mul_zero,zero_mul,zero_sub,neg_eq_zero,Finset.sum_eq_single i] at e
  · have hp : ∏ j ∈ Finset.univ.erase i, L j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj hj' =>
      hh ⟨j,(Finset.mem_erase.mp hj).1.symm,hj'⟩
    exact (mul_eq_zero.mp e).resolve_right (mul_ne_zero (mul_ne_zero (a.2.1 i) hp) hd)
  · intro j _ hj
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm,Finset.mem_univ _⟩) hi,
      mul_zero,zero_mul]
  · simp

theorem zero_boundary (h : P.Proper) (t : P.transverseRows) {w : Residues K} (a : active w)
    (L : Fin 4 → K) (he : ∀ d, P.eqForm w L d = 0)
    (hs : P.linNum L * ∏ i, L i = 0) :
    (∏ i, L i = 0) ∧ (P.linNum L = 0 ∨ Double L) := by
  have hh : ∏ i, L i = 0 := by
    by_contra bad
    obtain ⟨d,hd⟩ := P.slope_nonzero h t
    have e := he d
    rw [eqForm,(mul_eq_zero.mp hs).resolve_right bad,zero_mul,sub_zero] at e
    exact mul_ne_zero (mul_ne_zero a.1 bad) hd e
  exact ⟨hh, P.zero_single h a L he hh⟩

theorem double_zero (w : Residues K) {L : Fin 4 → K} (b : Double L) (d : Pt K) :
    P.eqForm w L d = 0 := by
  obtain ⟨i,j,hij,hi,hj⟩ := b
  rw [eqForm,Finset.prod_eq_zero (Finset.mem_univ i) hi,mul_zero,zero_mul]
  have e (k : Fin 4) : ∏ l ∈ Finset.univ.erase k, L l = 0 := by
    by_cases h : i = k
    · subst k
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩) hj
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩) hi
  simp [e]

theorem num_slack (h : P.Proper) (x : Pt K) : P.linNum (P.slack x) = P.A x :=
  (P.decomposeA h.1 x 0).symm

theorem slope_eq (h : P.Proper) (x : Pt K) (i : Fin 4) :
    P.slope x = P.alpha i * dot (P.w i) x + P.beta i * dot (P.w (i+2)) x := by
  have b := (P.decomposeA h.1 x 0).symm.trans (P.decomposeA h.1 x i)
  have c := (P.decomposeA h.1 (0,0) 0).symm.trans (P.decomposeA h.1 (0,0) i)
  unfold slope linNum
  simp only [slack,dot, mul_zero,add_zero, show (0:Fin 4)+2=2 by rfl] at *
  linear_combination b-c

theorem double_num (h : P.Proper) {L : Fin 4 → K}
    (e : ∀ i, P.linNum L = P.alpha i * L i + P.beta i * L (i+2))
    (hs : ∏ i, L i = 0) (hn : P.linNum L = 0) : Double L := by
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hs
  rw [e i,hi,mul_zero,zero_add] at hn
  exact ⟨i,i+2,by fin_cases i <;> decide,hi,(mul_eq_zero.mp hn).resolve_left (P.coefficients_ne h i).2⟩

theorem no_infinity (h : P.Proper) (t : P.transverseRows) {w : Residues K}
    (a : active w) (x : Pt K) (he : ∀ d, P.eqForm w (fun i => dot (P.w i) x) d = 0) :
    x = (0,0) := by
  let L := fun i => dot (P.w i) x
  have e : (w.1-∑ i, w.2 i) * (P.linNum L * ∏ i, L i) = 0 := by
    have hs (i : Fin 4) : w.2 i * (∏ j ∈ Finset.univ.erase i, L j) * L i = w.2 i * ∏ i, L i := by
      rw [mul_assoc,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have r : w.1 * (∏ i, L i) * P.linNum L -
        P.linNum L * ∑ i, w.2 i * (∏ j ∈ Finset.univ.erase i, L j) * L i = 0 := he x
    simp_rw [hs,← Finset.sum_mul] at r
    linear_combination r
  obtain ⟨hs,hu⟩ := P.zero_boundary h t a L he
    ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr a.2.2))
  obtain ⟨i,j,hij,hi,hj⟩ : Double L := hu.elim (P.double_num h (P.slope_eq h x) hs) id
  exact dot_zero_pair (P.allDet h t hij) hi hj
end Wach.Frame
