import Mathlib.Analysis.Calculus.Deriv.Add
import Strengthening.CubicMass
import Strengthening.CubicIndex
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace Strengthening
open Wach
variable {n : ℕ}

theorem area_pairs (q : Fin n → Pt ℝ) (t : Fin n → ℝ) (l : List (Fin n)) :
    area (steps q t l) = pairs (fun i j => det (q i) (q j) * t i * t j) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [steps_cons,area,pairs,ih]
    congr 1
    clear ih
    induction l with
    | nil => simp [steps,displacement,det]
    | cons j l h =>
      rw [steps_cons,displacement,List.map_cons,List.sum_cons,← h]
      simp [det]; ring

variable [NeZero n] (p : Fin n → Pt ℝ) (z : Pt ℝ)

theorem II2_chain (hp : (edgeFrame p).Genuine) :
    (∀ i j k, i < j → j < k → 0 < det (p j - p i) (p k - p i)) ∧
    ∀ t : Fin n → ℝ,
      F p t = cubic (steps (shifted p z) t (List.finRange n)) ∧
      Q p z t = pairs (fun i j => det (p i-z) (p j-z) * t i * t j) (List.finRange n) ∧
      (Closed p z t → F p t = total t * Q p z t ∧
        ∀ l m : List (Fin n), l ++ m = List.finRange n →
          Q p z t = area (steps (shifted p z) t (m ++ l))) := by
  refine ⟨ordered_pos p hp,fun t => ?_⟩
  have he : F p t = cubic (steps (shifted p z) t (List.finRange n)) :=
    (expand_marked p hp z t _ (List.pairwise_lt_finRange _)).symm
  refine ⟨he,area_pairs _ _ _,fun hc => ?_⟩
  rw [closed_iff] at hc
  constructor
  · rw [he,closed_chain _ hc,mass_sum]; rfl
  · intro l m h
    rw [Q,← h]
    rw [← h] at hc
    simp only [steps,List.map_append] at hc ⊢
    exact area_cycle _ _ hc

theorem polygon_index (hp : (edgeFrame p).Genuine) (hz : (edgeFrame p).Inside z) :
    IndexOne (shifted p z) (List.finRange n) := by
  have hs := hp.size
  have hs' : ∃ l, List.finRange n = 0 :: l := by
    cases n with
    | zero => omega
    | succ n => simp [List.finRange_succ]
  obtain ⟨l,hl⟩ := hs'
  have hn := List.nodup_finRange n
  have hc := cyclic_range (n:=n)
  have hlt := List.pairwise_lt_finRange n
  have hlen := List.length_finRange (n:=n)
  rw [hl] at hn hc hlt hlen ⊢
  apply list_index _ _ _ hn
  · simp only [List.length_cons] at hlen
    omega
  · apply hc.imp
    intro i j hij
    rw [hij,shifted,shifted,adjacent_det]
    exact hz _
  · obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hlt
    apply hb.imp_of_mem
    intro j k hj hk hjk
    simp only [shifted,sub_sub_sub_cancel_right]
    exact ordered_pos p hp 0 j k (ha j hj) hjk

theorem exists_skip (hp : (edgeFrame p).Genuine) (hz : (edgeFrame p).Inside z)
    (hn : 5 ≤ n) :
    ∃ i : Fin n, 0 < det (p (i-1)-z) (p (i+1)-z) := by
  let b : Fin n := 0+1
  let c := b+1
  let d : Fin n := ⟨n-2,by omega⟩
  let e : Fin n := ⟨n-1,by omega⟩
  have hb : b.val = 1 := fin_next (i:=0) (by simp; omega)
  have hc : c.val = 2 := (fin_next (i:=b) (by omega)).trans (by omega)
  have hz0 : (0 : Fin n).val = 0 := rfl
  have hd : d.val = n-2 := rfl
  have he : e.val = n-1 := rfl
  by_cases h : 0 < det (p 0-z) (p c-z)
  · refine ⟨b,?_⟩
    rwa [show b-1 = 0 by unfold b; simp]
  · have hde : d+1 = e := Fin.ext ((fin_next (i:=d) (by omega)).trans (by omega))
    have hez : e+1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add]
      simp [he,show n - 1 + 1 = n by omega,Nat.mod_eq_of_lt (show 1 < n by omega)]
    refine ⟨e,?_⟩
    rw [show e-1 = d by rw [← hde, add_sub_cancel_right],hez]
    apply skip_det _ (p b-z) (p c-z) _
    · unfold b; rw [adjacent_det]; exact hz _
    · exact le_of_not_gt h
    · simp only [sub_sub_sub_cancel_right]
      exact ordered_pos p hp 0 b c (by omega) (by omega)
    · simp only [sub_sub_sub_cancel_right]
      exact ordered_pos p hp 0 b d (by omega) (by omega)
    · simp only [sub_sub_sub_cancel_right]
      exact ordered_pos p hp 0 c d (by omega) (by omega)

theorem II2_index (hp : (edgeFrame p).Genuine) (hz : (edgeFrame p).Inside z) :
    (∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ t, Closed p z t → f t = 0 → t ≠ 0 → Q p z t < 0) ∧
    (5 ≤ n → ∃ i : Fin n, 0 < det (p (i-1)-z) (p (i+1)-z)) ∧
    (∀ i : Fin n, 0 < det (p (i-1)-z) (p (i+1)-z) →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ p i-z = a • (p (i-1)-z) + b • (p (i+1)-z)) := by
  obtain ⟨f,hf⟩ := polygon_index p z hp hz
  refine ⟨⟨f,fun t hc h hne => ?_⟩,exists_skip p z hp hz,fun i hd => ?_⟩
  · by_contra! hq
    exact hne (funext fun i => hf t ((closed_iff ..).mp hc) h hq i (List.mem_finRange _))
  · have h₁ : 0 < det (p (i-1)-z) (p i-z) := by
      simpa only [sub_add_cancel] using
        (show 0 < det (p (i-1)-z) (p (i-1+1)-z) by rw [adjacent_det]; exact hz _)
    have h₂ : 0 < det (p i-z) (p (i+1)-z) := by rw [adjacent_det]; exact hz _
    exact ⟨_,_,div_pos h₂ hd,div_pos h₁ hd,decompose_point _ _ _ hd⟩

omit [NeZero n] in
theorem Q_smul (t : Fin n → ℝ) (r : ℝ) : Q p z (r • t) = r^2 * Q p z t := by
  rw [Q,Q,area_pairs,area_pairs,← pairs_smul]
  congr 1
  funext i j
  simp; ring

omit [NeZero n] in
theorem Closed.smul {p : Fin n → Pt ℝ} {z : Pt ℝ} {t : Fin n → ℝ}
    (h : Closed p z t) (r : ℝ) : Closed p z (r • t) := by
  simp only [Closed,Pi.smul_apply,smul_eq_mul,total,mul_assoc,← Finset.mul_sum] at *
  rw [h.1,h.2]
  constructor <;> ring

theorem directional (hz : (edgeFrame p).Inside z) (w : Fin n → ℝ) (hw : Closed p z w) :
    HasDerivAt (fun x : ℝ => Q p z (ell p 1 z + x • w)) (2 * total w) 0 := by
  have he : (fun x : ℝ => Q p z (ell p 1 z + x • w)) =
      fun x : ℝ => x^2 * Q p z w + (x * (2 * total w) + total (ell p 1 z)) := by
    funext x
    have h := (full_expansion p z hz _ (hw.smul x) 1).2
    rw [one_smul,Q_smul,one_mul,one_pow,one_mul] at h
    rw [add_comm,h,show total (x • w) = x * total w by simp [total,Finset.mul_sum]]
    ring
  rw [he]
  have hi := hasDerivAt_id' (0:ℝ)
  simpa [Pi.add_def] using! (((hi.pow 2).mul_const (Q p z w)).add
    ((hi.mul_const (2*total w)).add_const (total (ell p 1 z))))

omit [NeZero n] in
theorem Q_zero : Q p z 0 = 0 := by
  rw [Q,area_pairs]
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [pairs,ih]; simp

omit [NeZero n] in
theorem total_line (u v : Fin n → ℝ) (r : ℝ) :
    total (u + r • v) = total u + r * total v := by
  simp [total,Finset.sum_add_distrib,Finset.mul_sum]

theorem Q_ell (hz : (edgeFrame p).Inside z) :
    Closed p z (ell p 1 z) ∧ Q p z (ell p 1 z) = total (ell p 1 z) := by
  simpa [Q_zero,total] using
    full_expansion p z hz 0 (by simp [Closed,total]) 1

theorem mass_neg (hp : (edgeFrame p).Genuine) (hz : (edgeFrame p).Inside z)
    (w : Fin n → ℝ) (hc : Closed p z w) (hm : total w = 0) (hne : w ≠ 0) :
    Q p z w < 0 := by
  obtain ⟨f,hf⟩ := (II2_index p z hp hz).1
  let l := ell p 1 z
  have hl : 0 < total l := (II1_formula p 1 z hp one_pos hz).2.1
  have he : f l ≠ 0 := by
    intro he
    obtain ⟨h₁,h₂⟩ := Q_ell p z hz
    have hn : l ≠ 0 := by
      intro he
      rw [he] at hl
      simp [total] at hl
    have hw := hf l h₁ he hn
    rw [show Q p z l = total l from h₂] at hw
    exact (not_lt.mpr hl.le) hw
  let r : ℝ := -f w / f l
  have hr : f (w + r • l) = 0 := by
    rw [map_add,map_smul,smul_eq_mul,show r = -f w / f l from rfl,div_mul_cancel₀ _ he]
    ring
  have ht : w + r • l ≠ 0 := by
    intro ht
    have hm' := congrArg total ht
    rw [total_line,hm,zero_add,show total (0 : Fin n → ℝ) = 0 from by simp [total]] at hm'
    have hr0 := (mul_eq_zero.mp hm').resolve_right hl.ne'
    simp [hr0,hne] at ht
  obtain ⟨h₁,h₂⟩ := full_expansion p z hz w hc r
  have hq := hf _ h₁ hr ht
  rw [h₂,hm] at hq
  change Q p z w + (r * (2 * 0) + r ^ 2 * total l) < 0 at hq
  linarith [mul_nonneg (sq_nonneg r) hl.le]

theorem II2_mass (hp : (edgeFrame p).Genuine) (hz : (edgeFrame p).Inside z) :
    let l := ell p 1 z
    (∀ i, 0 < l i ∧ l i = (edgeFrame p).k (i-1) /
      ((edgeFrame p).slack z (i-1) * (edgeFrame p).slack z i)) ∧
    Closed p z l ∧ 0 < total l ∧ Q p z l = total l ∧
    total l = 2 * (edgeFrame p).polarArea z ∧
    ∀ w, Closed p z w →
      (Q p z (l+w) - Q p z l - Q p z w = 2 * total w) ∧
      HasDerivAt (fun x : ℝ => Q p z (l + x • w)) (2 * total w) 0 ∧
      (∀ r : ℝ, Q p z (w + r • l) = Q p z w + (r*(2*total w) + r^2 * total l)) ∧
      (total w = 0 → w ≠ 0 → Q p z w < 0) := by
  intro l
  obtain ⟨hi,ht,ha,_⟩ := II1_formula p 1 z hp one_pos hz
  obtain ⟨hc,hQ⟩ := Q_ell p z hz
  refine ⟨fun i => ⟨(hi i).2.2.2,?_⟩,hc,ht,hQ,by simpa using ha,fun w hw => ?_⟩
  · simp [l,ell,hdet_eq,lift_turn]
  refine ⟨?_,directional p z hz w hw,fun r => (full_expansion p z hz w hw r).2, mass_neg p z hp hz w hw⟩
  have h := (full_expansion p z hz w hw 1).2
  rw [one_smul,one_mul,one_pow,one_mul] at h
  rw [add_comm l w,show Q p z l = total l from hQ]
  unfold l
  rw [h]
  ring

theorem II2_fiber (p : Fin n → Pt ℝ) (s : ℝ) (z : Pt ℝ)
    (hp : (edgeFrame p).Genuine) (hs : 0 < s) (hz : (edgeFrame p).Inside z) :
    (∀ i, 0 < psi p s z i) ∧ total (psi p s z) = s ∧
    (∑ i, psi p s z i * (p i).1) = s * z.1 ∧
    (∑ i, psi p s z i * (p i).2) = s * z.2 ∧
    F p (psi p s z) = s^3 / (2 * (edgeFrame p).polarArea z) ∧
    ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) → total t = s →
      (∑ i, t i * (p i).1) = s * z.1 → (∑ i, t i * (p i).2) = s * z.2 →
      F p t ≤ s^3 / (2 * (edgeFrame p).polarArea z) ∧
      (F p t = s^3 / (2 * (edgeFrame p).polarArea z) ↔ t = psi p s z) := by
  obtain ⟨_,_,_,hpos,ht,hx,hy⟩ := II1_formula p s z hp hs hz
  obtain ⟨_,_,hl,hQ,hA,hneg⟩ := II2_mass p z hp hz
  let l := ell p 1 z
  let H := total l
  have hscale : psi p s z = (s/H) • l := by
    funext i
    rw [psi_unit p s z hp hs hz, Pi.smul_apply,smul_eq_mul]
    change s * l i / H = _
    ring
  have hc : Closed p z (psi p s z) := by rw [Closed,ht]; exact ⟨hx,hy⟩
  have ht' := ((II2_chain p z hp).2 (psi p s z)).2.2 hc
  have hH : 0 < H := hl
  have he : F p (psi p s z) = s^3 / (2 * (edgeFrame p).polarArea z) := by
    rw [ht'.1,ht,hscale,Q_smul,show Q p z l = H from hQ,← hA]
    change s * ((s / H)^2 * H) = s^3 / H
    field_simp
  refine ⟨fun i => (hpos i).1,ht,hx,hy,he,fun t _ hm h₁ h₂ => ?_⟩
  by_cases ht0 : t = psi p s z
  · subst t
    exact ⟨he.le,iff_of_true he rfl⟩
  have hc' : Closed p z t := by rw [Closed,hm]; exact ⟨h₁,h₂⟩
  let r := -(s/H)
  let w := t + r • l
  have hw : w ≠ 0 := by
    intro e
    change t + -(s/H) • l = 0 at e
    rw [neg_smul,← hscale,← sub_eq_add_neg,sub_eq_zero] at e
    exact ht0 e
  have hwm : total w = 0 := by
    rw [show w = t + r • l from rfl,total_line,hm]
    change s + -(s/H) * H = 0
    rw [neg_mul,div_mul_cancel₀ _ hH.ne',add_neg_cancel]
  obtain ⟨hwc,hwe⟩ := full_expansion p z hz t hc' r
  have hlt : Q p z w < 0 := (hneg w hwc).2.2.2 hwm hw
  have hq : Q p z t < s^2 / H := by
    have e : Q p z w = Q p z t - s^2/H := by
      rw [show Q p z w = _ from hwe,hm]
      change Q p z t + (-(s/H) * (2*s) + (-(s/H))^2 * H) = _
      field_simp
      ring
    exact sub_neg.mp (e ▸ hlt)
  have hf : F p t < s^3 / (2 * (edgeFrame p).polarArea z) := by
    rw [(((II2_chain p z hp).2 t).2.2 hc').1,hm,← hA]
    calc
      _ < s * (s^2 / H) := mul_lt_mul_of_pos_left hq hs
      _ = s^3 / H := by ring
  exact ⟨hf.le,iff_of_false hf.ne ht0⟩

end Strengthening
