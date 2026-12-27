import Sharp.Base
/-! Consecutive intersections in both directions. -/

noncomputable section
namespace Sharp.Frame
open RoundTwo.Gen
variable {m : ℕ} {R : Type} [Field R]
abbrev Tuple (m : ℕ) (R : Type) := Index m → V R

def line (u v : V R) : V R :=
  ((v.2-u.2) / det u v, (u.1-v.1) / det u v)

def rowsOf (r : Tuple m R) (j : Index m) : V R := line (r j) (r (σ m j))
def verticesOf (q : Tuple m R) (j : Index m) : V R := line (q ((σ m).symm j)) (q j)
def goodLines (q : Tuple m R) : Prop := ∀ j, det (q j) (q (σ m j)) ≠ 0

theorem line_left (u v : V R) (h : det u v ≠ 0) :
    u.1 * (line u v).1 + u.2 * (line u v).2 = 1 := by
  simp only [line]
  field_simp
  unfold det
  ring

theorem line_right (u v : V R) (h : det u v ≠ 0) :
    v.1 * (line u v).1 + v.2 * (line u v).2 = 1 := by
  simp only [line]
  field_simp
  unfold det
  ring

theorem line_unique (u v p : V R) (h : det u v ≠ 0)
    (hu : u.1*p.1 + u.2*p.2 = 1) (hv : v.1*p.1 + v.2*p.2 = 1) :
    line u v = p := by
  apply Prod.ext
  · exact (div_eq_iff h).2 (by unfold det; linear_combination -v.2*hu + u.2*hv)
  · exact (div_eq_iff h).2 (by unfold det; linear_combination v.1*hu - u.1*hv)

theorem det_line (u v w : V R) :
    det (line u v) (line v w) = det (v-u) (w-u) / (det u v * det v w) := by
  unfold line
  simp only [det, Prod.fst_sub, Prod.snd_sub]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem regular_lines {s : Param m R} (h : Regular s) :
    goodLines (moved s) ∧ goodLines (row s) := by
  refine ⟨h.2.2.1, ?_⟩
  intro j
  change det (line (moved s j) (moved s (σ m j))) (line (moved s (σ m j)) (moved s (σ m (σ m j)))) ≠ 0
  rw [det_line]
  exact div_ne_zero (h.2.2.2 j) (mul_ne_zero (h.2.2.1 j) (h.2.2.1 _))

theorem vertices_rows (p : Tuple m R) (hp : goodLines p) (hq : goodLines (rowsOf p)) :
    verticesOf (rowsOf p) = p := by
  funext j
  let i := (σ m).symm j
  have hij : σ m i = j := (σ m).apply_symm_apply j
  have hd := hq i
  rw [hij] at hd
  apply line_unique _ _ _ hd
  · have hu := line_right _ _ (hp i)
    rw [hij] at hu
    change (line (p i) (p (σ m i))).1 * (p j).1 + (line (p i) (p (σ m i))).2 * (p j).2 = 1
    rw [hij, mul_comm _ (p j).1, mul_comm _ (p j).2]
    exact hu
  · rw [mul_comm _ (p j).1, mul_comm _ (p j).2]
    exact line_left _ _ (hp j)

theorem rows_vertices (q : Tuple m R) (hq : goodLines q) (hp : goodLines (verticesOf q)) :
    rowsOf (verticesOf q) = q := by
  funext j
  apply line_unique _ _ _ (hp j)
  · have hu := line_right _ _ (hq ((σ m).symm j))
    rw [(σ m).apply_symm_apply] at hu
    rw [mul_comm _ (q j).1, mul_comm _ (q j).2]
    exact hu
  · simp only [verticesOf, Equiv.symm_apply_apply]
    rw [mul_comm _ (q j).1, mul_comm _ (q j).2]
    exact line_left _ _ (hq j)

theorem regular_turn {p : Tuple m R} (hq : goodLines (rowsOf p)) :
    ∀ j, turn p j (σ m j) (σ m (σ m j)) ≠ 0 := by
  intro j
  have hk := hq j
  rw [rowsOf,rowsOf,det_line] at hk
  intro ht
  exact hk (by unfold turn at ht; rw [ht,zero_div])

end Sharp.Frame
