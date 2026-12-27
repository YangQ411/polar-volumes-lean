import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Wach.Core
import Mathlib.Basic.Real.Basic

/-! Ordered signed area of a polygonal chain. A marked edge is a vector u
accompanied by a mass t. On a fibre the data are u = t (p - z). -/
noncomputable section
namespace Strengthening
open Wach

abbrev Edge := Pt ℝ × ℝ

def mark (p z : Pt ℝ) (t : ℝ) : Edge :=
  ((t*(p.1-z.1),t*(p.2-z.2)),t)

def triple (a b c : Edge) : ℝ :=
  a.2 * det b.1 c.1 - b.2 * det a.1 c.1 + c.2 * det a.1 b.1

theorem marked_triple (a b c z : Pt ℝ) (r s t : ℝ) :
    triple (mark a z r) (mark b z s) (mark c z t) =
      det (b-a) (c-a) * r * s * t := by
  simp [mark,triple,det]
  ring

noncomputable def displacement : List Edge → Pt ℝ
  | [] => 0
  | a :: l => a.1 + displacement l

noncomputable def mass : List Edge → ℝ
  | [] => 0
  | a :: l => a.2 + mass l

/-- Pair sum in the given list order. -/
noncomputable def area : List Edge → ℝ
  | [] => 0
  | a :: l => det a.1 (displacement l) + area l

noncomputable def pairSum (a : Edge) : List Edge → ℝ
  | [] => 0
  | b :: l => (l.map (triple a b)).sum + pairSum a l

/-- Sum of the signed determinants over exactly the ordered triples. -/
noncomputable def cubic : List Edge → ℝ
  | [] => 0
  | a :: l => pairSum a l + cubic l

/-- The coefficient of uᵢ in this sum is the mass of edge i plus twice
the total mass of all preceding edges. -/
noncomputable def moment : List Edge → Pt ℝ
  | [] => 0
  | a :: l =>
      (a.2*a.1.1 + 2*a.2*(displacement l).1 + (moment l).1,
       a.2*a.1.2 + 2*a.2*(displacement l).2 + (moment l).2)

theorem sum_triple (a b : Edge) (l : List Edge) :
    (l.map (triple a b)).sum = triple a b (displacement l, mass l) := by
  induction l with
  | nil => simp [displacement,mass,triple,det]
  | cons c l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [displacement,mass,triple,det]
    ring

theorem pair_formula (a : Edge) (l : List Edge) :
    pairSum a l = a.2 * area l + mass l * det a.1 (displacement l) - det a.1 (moment l) := by
  induction l with
  | nil => simp [pairSum,area,mass,displacement,moment,det]
  | cons b l ih =>
    rw [pairSum,sum_triple,ih]
    simp [area,mass,displacement,moment,triple,det]
    ring

theorem cubic_formula (l : List Edge) :
    cubic l = mass l * area l - det (displacement l) (moment l) := by
  induction l with
  | nil => simp [cubic,mass,area,displacement,moment,det]
  | cons a l ih =>
    rw [cubic,pair_formula,ih]
    simp [area,mass,displacement,moment,det]
    ring

theorem closed_chain (l : List Edge) (h : displacement l = 0) :
    cubic l = mass l * area l := by
  rw [cubic_formula,h]
  simp [det]

theorem deletion (u v : Pt ℝ) (a b x y t : ℝ) (l : List Edge) :
    let left : Edge := ((x*u.1,x*u.2), x)
    let middle : Edge := ((t*(a*u.1+b*v.1),t*(a*u.2+b*v.2)), t)
    let right : Edge := ((y*v.1,y*v.2), y)
    let newLeft : Edge := (((x+a*t)*u.1,(x+a*t)*u.2), x+a*t)
    let newRight : Edge := (((y+b*t)*v.1,(y+b*t)*v.2), y+b*t)
    displacement (left::middle::right::l) = displacement (newLeft::newRight::l) ∧
    area (left::middle::right::l) = area (newLeft::newRight::l) - a*b*det u v*t^2 := by
  dsimp
  constructor
  · ext <;> simp [displacement] <;> ring
  · simp [area,displacement,det]
    ring

end Strengthening

namespace Strengthening
open Wach

theorem disp_append (l m : List Edge) :
    displacement (l ++ m) = displacement l + displacement m := by
  induction l with
  | nil => simp [displacement]
  | cons a l ih => simp [displacement,ih,add_assoc]

theorem area_append (l m : List Edge) :
    area (l ++ m) = area l + area m + det (displacement l) (displacement m) := by
  induction l with
  | nil => simp [displacement,area,det]
  | cons a l ih =>
    rw [List.cons_append, area,area,disp_append,ih]
    simp [det,displacement]; ring

theorem area_cycle (l m : List Edge) (hc : displacement (l ++ m) = 0) :
    area (l ++ m) = area (m ++ l) := by
  rw [disp_append,add_eq_zero_iff_eq_neg] at hc
  rw [area_append,area_append,hc]
  simp [det]; ring

variable {ι : Type*}
def steps (q : ι → Pt ℝ) (t : ι → ℝ) (l : List ι) : List Edge :=
  l.map fun i => ((t i * (q i).1, t i * (q i).2),t i)

theorem steps_cons (q : ι → Pt ℝ) (t : ι → ℝ) (i : ι) (l : List ι) :
    steps q t (i::l) = ((t i * (q i).1, t i * (q i).2),t i) :: steps q t l := rfl

def IndexOne (q : ι → Pt ℝ) (l : List ι) : Prop :=
  ∃ f : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ t, displacement (steps q t l) = 0 → f t = 0 →
    0 ≤ area (steps q t l) → ∀ i ∈ l, t i = 0

theorem index_rotate (q : ι → Pt ℝ) (l m : List ι) (h : IndexOne q (m ++ l)) :
    IndexOne q (l ++ m) := by
  obtain ⟨f,h⟩ := h
  refine ⟨f,fun t hc hf ha i hi => ?_⟩
  simp only [steps,List.map_append] at hc ha
  rw [area_cycle _ _ hc] at ha
  apply h t _ hf _ i
  · simpa only [List.mem_append,or_comm] using hi
  · simpa only [steps,List.map_append,disp_append,add_comm] using hc
  · simpa only [steps,List.map_append] using ha

def merge [DecidableEq ι] (i j k : ι) (a b : ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun t x := if x = i then t i + a * t j else if x = k then t k + b * t j else t x
  map_add' u v := by ext x; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c u := by ext x; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; split_ifs <;> ring

theorem decompose_point (u v w : Pt ℝ) (hd : 0 < det u w) :
    v = (det v w / det u w) • u + (det u v / det u w) • w := by
  apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_def,smul_eq_mul]
  all_goals field_simp; unfold det; ring

theorem delete_one (q : ι → Pt ℝ) (i j k : ι) (l : List ι)
    (hn : (i::j::k::l).Nodup) (hij : 0 < det (q i) (q j))
    (hjk : 0 < det (q j) (q k)) (hik : 0 < det (q i) (q k))
    (h : IndexOne q (i::k::l)) : IndexOne q (i::j::k::l) := by
  classical
  let a := det (q j) (q k) / det (q i) (q k)
  let b := det (q i) (q j) / det (q i) (q k)
  have ha : 0 < a := div_pos hjk hik
  have hb : 0 < b := div_pos hij hik
  have hj : q j = a • q i + b • q k := decompose_point _ _ _ hik
  simp only [List.nodup_cons,List.mem_cons,not_or] at hn
  let R := merge i j k a b
  obtain ⟨f,h⟩ := h
  refine ⟨f.comp R,fun t hc hf hQ => ?_⟩
  have hRi : R t i = t i + a * t j := ite_eq_left rfl
  have hRk : R t k = t k + b * t j := by
    change (if k = i then _ else if k = k then _ else _) = _
    rw [ite_eq_right (Ne.symm hn.1.2.1),ite_eq_left rfl]
  have hRl (x : ι) (hx : x ∈ l) : R t x = t x := by
    have hi : x ≠ i := fun he => hn.1.2.2 (he ▸ hx)
    have hk : x ≠ k := fun he => hn.2.2.1 (he ▸ hx)
    change (if x = i then _ else if x = k then _ else _) = _
    rw [ite_eq_right hi,ite_eq_right hk]
  have hs : steps q (R t) l = steps q t l := by
    apply List.map_congr_left
    intro x hx
    rw [hRl x hx]
  have he : displacement (steps q t (i::j::k::l)) = displacement (steps q (R t) (i::k::l)) ∧
      area (steps q t (i::j::k::l)) = area (steps q (R t) (i::k::l)) - a*b*det (q i) (q k)*(t j)^2 := by
    simp only [steps_cons,hRi,hRk,hs,hj,Prod.fst_add,Prod.snd_add,Prod.smul_def,smul_eq_mul]
    exact deletion _ _ _ _ _ _ _ _
  rw [he.1] at hc
  rw [he.2] at hQ
  have hd := mul_pos (mul_pos ha hb) hik
  have h0 := h (R t) hc hf (by linarith [mul_nonneg hd.le (sq_nonneg (t j))])
  have hZ : steps q (R t) (i::k::l) = steps q 0 (i::k::l) := by
    apply List.map_congr_left
    intro x hx
    simp [h0 x hx]
  have hz (m : List ι) : area (steps q 0 m) = 0 := by
    induction m with
    | nil => rfl
    | cons x m ih => simp [steps_cons,area,ih,det]
  rw [hZ,hz] at hQ
  have ht : t j = 0 := by
    by_contra hnz
    linarith [mul_pos hd (sq_pos_of_ne_zero hnz)]
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl|rfl|rfl|hx
  · simpa [hRi,ht] using h0 x (by simp)
  · exact ht
  · simpa [hRk,ht] using h0 x (by simp)
  · rw [← hRl x hx]
    exact h0 x (by simp [hx])

end Strengthening
