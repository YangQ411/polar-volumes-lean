import Wach.PolarArea
import Wach.R13_PRECISION

noncomputable section
namespace Wach.Frame
open PolarVolumes.Area MeasureTheory
open scoped ENNReal
variable {n : ℕ} [NeZero n] (P : Frame ℝ n)

def shift (x : Pt ℝ) (i : Fin n) : Plane := ![(P.v i).1-x.1, (P.v i).2-x.2]

def outer (x : Pt ℝ) (i : Fin n) : Plane :=
  ![-(P.w i).1 / P.slack x i, -(P.w i).2 / P.slack x i]

def polarArea (x : Pt ℝ) : ℝ :=
  (volume {y : Plane | ∀ v ∈ convexHull ℝ (Set.range (P.shift x)), PolarVolumes.Area.dot v y ≤ 1}).toReal

omit [NeZero n] in
theorem polarArea_eq (x : Pt ℝ) : P.polarArea x = (volume (polar (P.shift x))).toReal := by
  unfold polarArea
  congr 2
  ext y
  constructor
  · exact fun h i => h _ (subset_convexHull ℝ _ (Set.mem_range_self i))
  · intro h v hv
    have cv : Convex ℝ {u : Plane | PolarVolumes.Area.dot u y ≤ 1} := by
      apply convex_halfSpace_le
      constructor
      · intro a b; simp [PolarVolumes.Area.dot]; ring
      · intro a b; simp [PolarVolumes.Area.dot]; ring
    exact convexHull_min (by rintro _ ⟨i,rfl⟩; exact h i) cv hv

omit [NeZero n] in
theorem vertex_unit (x : Pt ℝ) (hx : P.Inside x) (i j : Fin n) :
    PolarVolumes.Area.dot (P.shift x j) (P.outer x i) =
      1 - P.slack (P.v j) i / P.slack x i := by
  have hi := hx i
  simp [PolarVolumes.Area.dot,shift,outer]
  field_simp
  unfold slack Wach.dot
  ring

omit [NeZero n] in
theorem wedge_eq (x : Pt ℝ) (i j : Fin n) :
    wedge (P.outer x i) (P.outer x j) =
      det (P.w i) (P.w j) / (P.slack x i * P.slack x j) := by
  simp [wedge,outer,det,div_eq_mul_inv]
  ring

omit [NeZero n] in
private theorem cone {p : Fin n → Plane} {l r : Plane} {i : Fin n}
    (pos : 0 < wedge l r) (a : PolarVolumes.Area.dot (p i) l = 1)
    (b : PolarVolumes.Area.dot (p i) r = 1)
    (u : ∃ j, PolarVolumes.Area.dot (p j) l = 1 ∧ PolarVolumes.Area.dot (p j) r < 1)
    (v : ∃ j, PolarVolumes.Area.dot (p j) r = 1 ∧ PolarVolumes.Area.dot (p j) l < 1)
    (y : Plane) (hy : ∀ j, PolarVolumes.Area.dot (p j) y ≤ PolarVolumes.Area.dot (p i) y) :
    0 ≤ wedge l y ∧ 0 ≤ wedge y r := by
  obtain ⟨j,hj,gj⟩ := u
  obtain ⟨k,hk,gk⟩ := v
  have hi := hy j
  have he := hy k
  rw [coords pos y,dot_add,dot_add,dot_smul,dot_smul,dot_smul,dot_smul,hj,a,b] at hi
  rw [coords pos y,dot_add,dot_add,dot_smul,dot_smul,dot_smul,dot_smul,hk,a,b] at he
  constructor
  · by_contra! hneg
    have hs := mul_lt_mul_of_neg_left gj (div_neg_of_neg_of_pos hneg pos)
    linarith
  · by_contra! hneg
    have hs := mul_lt_mul_of_neg_left gk (div_neg_of_neg_of_pos hneg pos)
    linarith

private theorem far (hn : 3 ≤ n) (i : Fin n) : i+1+1 ≠ i := by
  intro h
  rw [add_assoc] at h
  have ho : (1 + 1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have := congrArg Fin.val ho
  simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.mod_eq_of_lt (show 2 < n by omega)] at this

theorem inj_vertex (h : P.Genuine) : Function.Injective P.v := by
  intro i j e
  by_contra hj
  have ht := (h.incident i).1
  rw [e] at ht
  by_cases he : i = j+1
  · have ht' := (h.incident i).2
    rw [e,he] at ht'
    exact (h.strict j (j+1+1) (far h.size j) (step_ne h.size _)).ne' ht'
  · exact (h.strict j i hj he).ne' ht

set_option maxHeartbeats 1000000 in
theorem area_formula (h : P.Genuine) (x : Pt ℝ) (hx : P.Inside x) :
    P.polarArea x = P.A x / (2 * P.D x) := by
  let l := fun i => if P.sense = 1 then P.outer x i else P.outer x (i+1)
  let r := fun i => if P.sense = 1 then P.outer x (i+1) else P.outer x i
  have hw (i : Fin n) : wedge (l i) (r i) =
      P.k i / (P.slack x i * P.slack x (i+1)) := by
    rcases h.orientation with e | e
    · simp [l,r,e,k,P.wedge_eq]
    · simp [l,r,e,k,P.wedge_eq,det,show (-1 : ℝ) ≠ 1 by norm_num]
      ring
  have ht (i : Fin n) : 0 < wedge (l i) (r i) := by
    rw [hw]; exact div_pos (h.turn i) (mul_pos (hx i) (hx _))
  have hj : Function.Injective (P.shift x) := by
    intro i j he
    apply P.inj_vertex h
    apply Prod.ext
    · exact sub_left_inj.mp (congrFun he 0)
    · exact sub_left_inj.mp (congrFun he 1)
  have unit (i : Fin n) : PolarVolumes.Area.dot (P.shift x i) (l i) = 1 ∧
      PolarVolumes.Area.dot (P.shift x i) (r i) = 1 := by
    unfold l r
    split <;> simp [P.vertex_unit x hx,(h.incident i).1,(h.incident i).2]
  have sup (i j : Fin n) : PolarVolumes.Area.dot (P.shift x j) (P.outer x i) ≤ 1 := by
    rw [P.vertex_unit x hx]
    apply sub_le_self
    apply div_nonneg _ (hx _).le
    by_cases a : i = j
    · rw [a,(h.incident j).1]
    by_cases b : i = j+1
    · rw [b,(h.incident j).2]
    exact (h.strict j i a b).le
  have left (i j : Fin n) : PolarVolumes.Area.dot (P.shift x j) (l i) ≤ 1 := by
    unfold l
    split <;> exact sup _ _
  have right (i j : Fin n) : PolarVolumes.Area.dot (P.shift x j) (r i) ≤ 1 := by
    unfold r
    split <;> exact sup _ _
  have neighbor (i : Fin n) :
      (∃ j, PolarVolumes.Area.dot (P.shift x j) (l i) = 1 ∧ PolarVolumes.Area.dot (P.shift x j) (r i) < 1) ∧
      (∃ j, PolarVolumes.Area.dot (P.shift x j) (r i) = 1 ∧ PolarVolumes.Area.dot (P.shift x j) (l i) < 1) := by
    have a : ∃ j, PolarVolumes.Area.dot (P.shift x j) (P.outer x i) = 1 ∧
        PolarVolumes.Area.dot (P.shift x j) (P.outer x (i+1)) < 1 := by
      refine ⟨i-1, ?_, ?_⟩
      · have ha := (h.incident (i-1)).2
        rw [sub_add_cancel] at ha
        simp [P.vertex_unit x hx,ha]
      · rw [P.vertex_unit x hx]
        exact sub_lt_self _ (div_pos (h.strict (i-1) (i+1)
          (by simpa only [sub_add_cancel] using far h.size (i-1))
          (by rw [sub_add_cancel]; exact step_ne h.size i)) (hx _))
    have b : ∃ j, PolarVolumes.Area.dot (P.shift x j) (P.outer x (i+1)) = 1 ∧
        PolarVolumes.Area.dot (P.shift x j) (P.outer x i) < 1 := by
      refine ⟨i+1, ?_, ?_⟩
      · simp [P.vertex_unit x hx,(h.incident (i+1)).1]
      · rw [P.vertex_unit x hx]
        exact sub_lt_self _ (div_pos (h.strict (i+1) i (step_ne h.size i).symm
          (far h.size i).symm) (hx i))
    unfold l r
    split
    · exact ⟨a,b⟩
    · exact ⟨b,a⟩
  rw [P.polarArea_eq, polar_vol (P.shift x) l r hj ht (fun i => (unit i).1)
    (fun i => (unit i).2) left right
    (fun i => cone (ht i) (unit i).1 (unit i).2 (neighbor i).1 (neighbor i).2),
    ENNReal.toReal_sum (by intros; exact ENNReal.ofReal_ne_top), A, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (ht i).le (by norm_num)),hw]
  have hd : (∏ j ∈ others i, P.slack x j) * P.slack x (i+1) * P.slack x i = P.D x := by
    rw [(P.twoOmissions h.size x i).1]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hprod : 0 < ∏ j ∈ others i, P.slack x j := Finset.prod_pos fun _ _ => hx _
  have hi := hx i
  have hj' := hx (i+1)
  rw [← hd,Ai]
  field_simp
  <;> ring
end Wach.Frame
