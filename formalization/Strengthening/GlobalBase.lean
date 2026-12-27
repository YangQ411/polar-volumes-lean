import Strengthening.Cubic

/-! Passage from closed fibers to the entire nonnegative mass simplex. -/
noncomputable section
namespace Strengthening
open Wach IntermediateField
variable {n : ℕ} [NeZero n]

def imagePt (p : Fin n → Pt ℝ) (s : ℝ) (t : Fin n → ℝ) : Pt ℝ :=
  ((∑ i, t i * (p i).1) / s, (∑ i, t i * (p i).2) / s)

def FiberResult (p : Fin n → Pt ℝ) (s : ℝ) : Prop :=
  ∀ z : Pt ℝ, (edgeFrame p).Inside z →
    (∀ i, 0 < psi p s z i) ∧ total (psi p s z) = s ∧
    (∑ i, psi p s z i * (p i).1) = s * z.1 ∧
    (∑ i, psi p s z i * (p i).2) = s * z.2 ∧
    F p (psi p s z) = s^3 / (2 * (edgeFrame p).polarArea z) ∧
    ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → total t = s →
      (∑ i, t i * (p i).1) = s * z.1 → (∑ i, t i * (p i).2) = s * z.2 →
      F p t ≤ s^3 / (2 * (edgeFrame p).polarArea z) ∧
      (F p t = s^3 / (2 * (edgeFrame p).polarArea z) ↔ t = psi p s z)

def GlobalResult (p : Fin n → Pt ℝ) (s : ℝ) (z : Pt ℝ) : Prop :=
  (∀ i, 0 < psi p s z i) ∧ total (psi p s z) = s ∧
  (∑ i, psi p s z i * (p i).1) = s * z.1 ∧
  (∑ i, psi p s z i * (p i).2) = s * z.2 ∧
  F p (psi p s z) = s^3 / (2 * (edgeFrame p).polarArea z) ∧
  (∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → total t = s →
    F p t ≤ s^3 / (2 * (edgeFrame p).polarArea z) ∧
    (F p t = s^3 / (2 * (edgeFrame p).polarArea z) ↔ t = psi p s z)) ∧
  ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → total t = s →
    ¬ (edgeFrame p).Inside (imagePt p s t) → F p t = 0

def FieldResult (q : Fin n → Pt ℚ) (s : ℝ) (z : Pt ℝ) : Prop :=
  let p := realVertices q
  let t := psi p s z
  let V := (edgeFrame p).polarArea z
  tupleField (fun i => t i / s) = adjoin ℚ {z.1,z.2} ∧
  tupleField t = adjoin ℚ {s,z.1,z.2} ∧
  ℚ⟮F p t / s^3⟯ = ℚ⟮V⟯ ∧
  ℚ⟮V⟯ ≤ adjoin ℚ {z.1,z.2} ∧
  adjoin ℚ {s,F p t} = adjoin ℚ {s,V} ∧
  ((∃ a : ℚ, (a : ℝ) = s) → tupleField t = adjoin ℚ {z.1,z.2} ∧ ℚ⟮F p t⟯ = ℚ⟮V⟯)

omit [NeZero n] in
theorem F_zero_two (p : Fin n → Pt ℝ) (t : Fin n → ℝ) (a b : Fin n)
    (hs : ∀ i, t i ≠ 0 → i = a ∨ i = b) : F p t = 0 := by
  have h : minor p t = fun _ _ _ => 0 := by
    funext i j k
    by_cases hi : t i = 0
    · simp [minor,hi]
    by_cases hj : t j = 0
    · simp [minor,hj]
    by_cases hk : t k = 0
    · simp [minor,hk]
    rcases hs i hi with rfl | rfl <;> rcases hs j hj with rfl | rfl <;>
      rcases hs k hk with rfl | rfl <;> simp [minor,det] <;> ring_nf <;> simp
  have pairs0 (l : List (Fin n)) : pairs (fun _ _ => 0) l = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [pairs,ih,add_zero]
      clear ih
      induction l <;> simp_all
  rw [F,h]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [triples,pairs0,ih,add_zero]

variable {p : Fin n → Pt ℝ} {s : ℝ} {z : Pt ℝ}

theorem boundary_zero (hp : (edgeFrame p).Genuine) (hs : 0 < s)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) (hm : total t = s)
    (hb : ¬ (edgeFrame p).Inside (imagePt p s t)) : F p t = 0 := by
  unfold Frame.Inside at hb
  push Not at hb
  obtain ⟨j,hj⟩ := hb
  let P := edgeFrame p
  have hx : s * (imagePt p s t).1 = ∑ i, t i * (p i).1 := mul_div_cancel₀ _ hs.ne'
  have hy : s * (imagePt p s t).2 = ∑ i, t i * (p i).2 := mul_div_cancel₀ _ hs.ne'
  have eq : ∑ i, t i * P.slack (p i) j = s * P.slack (imagePt p s t) j := by
    have e (i) : t i * P.slack (p i) j =
        t i * P.c j + (t i * (p i).1 * (P.w j).1 + t i * (p i).2 * (P.w j).2) := by
      unfold Frame.slack Wach.dot
      ring
    simp_rw [e]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
      ← Finset.sum_mul,← hx,← hy,show (∑ i, t i) = s from hm,Frame.slack,Wach.dot]
    ring
  have pos (i) (hi : i ≠ j) (hi' : i ≠ j+1) : 0 < P.slack (p i) j := by
    rw [show P = edgeFrame p from rfl,edge_slack]
    exact side_pos p hp j i hi hi'
  have nn (i) : 0 ≤ t i * P.slack (p i) j := by
    apply mul_nonneg (ht i)
    by_cases hi : i = j
    · rw [hi,show P = edgeFrame p from rfl,edge_slack]
      simp [det]
    by_cases hi' : i = j+1
    · rw [hi',show P = edgeFrame p from rfl,edge_slack]
      simp [det,mul_comm]
    exact (pos i hi hi').le
  apply F_zero_two p t j (j+1)
  intro i hi
  by_contra! he
  have h := Finset.single_le_sum (f := fun i => t i * P.slack (p i) j)
    (fun k _ => nn k) (Finset.mem_univ i)
  rw [eq] at h
  exact (mul_pos ((ht i).lt_of_ne hi.symm) (pos i he.1 he.2)).not_ge
    (h.trans (mul_nonpos_of_nonneg_of_nonpos hs.le hj))

theorem area_positive (hp : (edgeFrame p).Genuine) (hz : (edgeFrame p).Inside z) :
    0 < (edgeFrame p).polarArea z := by
  obtain ⟨_,ha,hd,_⟩ := (edgeFrame p).interior_model hp hz
  rw [Frame.area_formula _ hp z hz]
  exact div_pos ha (mul_pos (by norm_num) hd)

theorem II2_global_aux (fiber : FiberResult p s)
    (hp : (edgeFrame p).Genuine) (hs : 0 < s) (hz : (edgeFrame p).Inside z)
    (hm : IsMinOn (edgeFrame p).polarArea {x | (edgeFrame p).Inside x} z)
    (hu : ∀ x, (edgeFrame p).Inside x →
      IsMinOn (edgeFrame p).polarArea {x | (edgeFrame p).Inside x} x → x = z) :
    GlobalResult p s z := by
  obtain ⟨ht,htot,hx,hy,he,_⟩ := fiber z hz
  refine ⟨ht,htot,hx,hy,he,?_,boundary_zero hp hs⟩
  intro t hn hsum
  have hV := area_positive hp hz
  let x := imagePt p s t
  suffices h : F p t ≤ s^3 / (2 * (edgeFrame p).polarArea z) ∧
      (F p t = s^3 / (2 * (edgeFrame p).polarArea z) → t = psi p s z) from
    ⟨h.1,h.2,fun h => by rw [h,he]⟩
  by_cases h : (edgeFrame p).Inside x
  · obtain ⟨hle,heq⟩ := (fiber x h).2.2.2.2.2 t hn hsum
      (mul_div_cancel₀ _ hs.ne').symm (mul_div_cancel₀ _ hs.ne').symm
    have hle' : (edgeFrame p).polarArea z ≤ (edgeFrame p).polarArea x := hm h
    rcases hle'.eq_or_lt with eq | lt
    · have ex := hu x h (fun y hy => eq.symm.le.trans (hm hy))
      rw [ex] at hle heq
      exact ⟨hle,heq.mp⟩
    · have lt' := hle.trans_lt (div_lt_div_of_pos_left (pow_pos hs 3)
        (mul_pos (by norm_num : (0 : ℝ) < 2) hV) (mul_lt_mul_of_pos_left lt (by norm_num)))
      exact ⟨lt'.le,fun e => (lt'.ne e).elim⟩
  · rw [boundary_zero hp hs t hn hsum h]
    have hpos := div_pos (pow_pos hs 3) (mul_pos (by norm_num : (0:ℝ) < 2) hV)
    exact ⟨hpos.le,fun e => (hpos.ne e).elim⟩

theorem II2_global (p : Fin n → Pt ℝ) (s : ℝ) (z : Pt ℝ)
    (hp : (edgeFrame p).Genuine) (hs : 0 < s) (hz : (edgeFrame p).Inside z)
    (hm : IsMinOn (edgeFrame p).polarArea {x | (edgeFrame p).Inside x} z)
    (hu : ∀ x, (edgeFrame p).Inside x →
      IsMinOn (edgeFrame p).polarArea {x | (edgeFrame p).Inside x} x → x = z) :
    GlobalResult p s z :=
  II2_global_aux (fun x hx => II2_fiber p s x hp hs hx) hp hs hz hm hu

end Strengthening
