import Strengthening.Cells
import Strengthening.CubicBase
import Strengthening.CubicDef
import Mathlib.Data.List.Chain

noncomputable section
namespace Strengthening
open Wach
variable {n : ℕ} [NeZero n]

theorem fin_next {i : Fin n} (h : i.val+1 < n) :
    (i+1 : Fin n).val = i.val+1 := by
  rw [Fin.val_add]
  simp [Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (show 1 < n by omega)]

theorem cyclic_range :
    (List.finRange n ++ [0]).IsChain (fun i j => j = i + 1) := by
  apply List.isChain_iff_getElem.mpr
  intro i hi
  have hi' : i < n := by simpa using hi
  rw [List.getElem_append_left (i:=i) (by simpa using hi')]
  by_cases h : i+1 < n
  · rw [List.getElem_append_left (by simpa using h)]
    apply Fin.ext
    rw [fin_next (by simpa using h)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    apply Fin.ext
    have he : i+1 = n := by omega
    have hv : ((1:Fin n)).val = 1 % n := by simp
    rw [Fin.val_add,hv,Nat.add_mod_mod]
    simp [he]

theorem side_pos (p : Fin n → Pt ℝ) (hp : (edgeFrame p).Genuine)
    (i j : Fin n) (h₁ : j ≠ i) (h₂ : j ≠ i+1) :
    0 < det (p (i+1) - p i) (p j - p i) := by
  have h := hp.strict (j-1) i (by
    intro e
    apply h₂
    rw [e,sub_add_cancel]) (by rw [sub_add_cancel]; exact h₁.symm)
  rw [edge_slack,show (edgeFrame p).v (j-1) = p (j-1+1) from rfl,sub_add_cancel] at h
  exact h

theorem det_trans (u v w x : Pt ℝ) (huv : 0 < det u v)
    (huw : 0 < det u w) (hux : 0 < det u x) (hvw : 0 < det v w)
    (hwx : 0 < det w x) : 0 < det v x := by
  apply pos_of_mul_pos_right _ huw.le
  have e : det u w * det v x = det u v * det w x + det u x * det v w := by
    unfold det; ring
  rw [e]
  exact add_pos (mul_pos huv hwx) (mul_pos hux hvw)

theorem ordered_pos (p : Fin n → Pt ℝ) (hp : (edgeFrame p).Genuine)
    (i j k : Fin n) (hij : i < j) (hjk : j < k) :
    0 < det (p j - p i) (p k - p i) := by
  have hnext := fin_next (i:=i) (by omega)
  by_cases he : j = i+1
  · rw [he]
    exact side_pos p hp i k (by omega) (by omega)
  have hj := side_pos p hp i j (by omega) he
  suffices ∀ a : ℕ, ∀ w : Fin n, w.val = a → j < w →
      0 < det (p j - p i) (p w - p i) from this _ k rfl hjk
  intro a
  induction a with
  | zero => intros; omega
  | succ a ih =>
    intro w hw hjw
    let u : Fin n := ⟨a, by omega⟩
    have hu : u.val = a := rfl
    have huw : u + 1 = w := Fin.ext ((fin_next (i:=u) (by omega)).trans (by omega))
    have ht : 0 < det (p u - p i) (p w - p i) := by
      have e := side_pos p hp u i (by omega) (by rw [huw]; omega)
      rw [huw] at e
      convert e using 1
      simp [det]; ring
    by_cases hju : j = u
    · rwa [hju]
    exact det_trans (p (i+1) - p i) _ _ _ hj
      (side_pos p hp i u (by omega) (by omega))
      (side_pos p hp i w (by omega) (by omega))
      (ih u rfl (by omega)) ht

theorem adjacent_det (p : Fin n → Pt ℝ) (z : Pt ℝ) (i : Fin n) :
    det (p i-z) (p (i+1)-z) = (edgeFrame p).slack z i := by
  rw [edge_slack]; simp [det]; ring

omit [NeZero n] in
theorem disp_sum (q : Fin n → Pt ℝ) (t : Fin n → ℝ) :
    displacement (steps q t (List.finRange n)) =
      (∑ i, t i * (q i).1, ∑ i, t i * (q i).2) := by
  rw [← List.sum_ofFn,← List.sum_ofFn, List.ofFn_eq_map,List.ofFn_eq_map]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [steps_cons,displacement,ih]
    simp [Prod.mk_add_mk]

omit [NeZero n] in
theorem mass_sum (q : Fin n → Pt ℝ) (t : Fin n → ℝ) :
    mass (steps q t (List.finRange n)) = total t := by
  rw [total,← List.sum_ofFn,List.ofFn_eq_map]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih => simp [steps_cons,mass,ih]

def shifted {ι : Type*} (p : ι → Pt ℝ) (z : Pt ℝ) (i : ι) := p i - z
def Q (p : Fin n → Pt ℝ) (z : Pt ℝ) (t : Fin n → ℝ) :=
  area (steps (shifted p z) t (List.finRange n))

def Closed (p : Fin n → Pt ℝ) (z : Pt ℝ) (t : Fin n → ℝ) : Prop :=
  (∑ i, t i * (p i).1) = total t * z.1 ∧ (∑ i, t i * (p i).2) = total t * z.2

omit [NeZero n] in
theorem closed_iff (p : Fin n → Pt ℝ) (z : Pt ℝ) (t : Fin n → ℝ) :
    Closed p z t ↔ displacement (steps (shifted p z) t (List.finRange n)) = 0 := by
  rw [disp_sum]
  simp [Closed,shifted,total,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    Prod.ext_iff,sub_eq_zero]

omit [NeZero n] in
theorem pair_sum_marked (p : Fin n → Pt ℝ) (z : Pt ℝ) (t : Fin n → ℝ) (i : Fin n)
    (l : List (Fin n)) (hl : List.Pairwise (· < ·) l)
    (hi : ∀ j ∈ l, ∀ k ∈ l, j < k → 0 < det (p j-p i) (p k-p i)) :
    pairSum (mark (p i) z (t i)) (steps (shifted p z) t l) = pairs (minor p t i) l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h := List.pairwise_cons.mp hl
    rw [steps_cons,pairSum,pairs,ih h.2 (fun a ha b hb => hi a (by simp [ha]) b (by simp [hb]))]
    congr 1
    rw [steps,List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    change triple (mark (p i) z (t i)) (mark (p j) z (t j)) (mark (p k) z (t k)) = _
    rw [marked_triple,minor,abs_of_pos (hi j (by simp) k (by simp [hk]) (h.1 k hk))]

theorem expand_marked (p : Fin n → Pt ℝ) (hp : (edgeFrame p).Genuine)
    (z : Pt ℝ) (t : Fin n → ℝ) (l : List (Fin n)) (hl : List.Pairwise (· < ·) l) :
    cubic (steps (shifted p z) t l) = triples (minor p t) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h := List.pairwise_cons.mp hl
    rw [steps_cons,cubic,triples,ih h.2]
    exact congrArg (· + _) (pair_sum_marked p z t i l h.2 (fun j hj k _ hjk =>
      ordered_pos p hp i j k (h.1 j hj) hjk))

end Strengthening
