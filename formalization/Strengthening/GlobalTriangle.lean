import Strengthening.GlobalBase
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Sharp triangle optimization and irrational masses. -/
noncomputable section
namespace Strengthening.UnitTri
open Wach IntermediateField

def p : Fin 3 → Pt ℝ := ![(0,0),(1,0),(0,1)]
def z : Pt ℝ := (1/3,1/3)
def uniform (s : ℝ) : Fin 3 → ℝ := fun _ => s/3

theorem genuine : (edgeFrame p).Genuine := by
  apply edge_genuine p (by norm_num)
  intro i j hji hji'
  fin_cases i <;> fin_cases j <;> norm_num [p,det,Fin.reduceFinMk] at *

theorem inside : (edgeFrame p).Inside z := by
  intro i
  rw [edge_slack]
  fin_cases i <;> norm_num [p,z,det,Fin.reduceFinMk]

theorem cubic (t : Fin 3 → ℝ) : F p t = t 0 * t 1 * t 2 := by
  rw [F,show List.finRange 3 = [0,1,2] by decide]
  norm_num [triples,pairs,minor,p,det]

theorem moments (s : ℝ) (hs : 0 < s) (x : Pt ℝ) (hx : (edgeFrame p).Inside x) :
    let t := psi p s x
    t 0 + t 1 + t 2 = s ∧ t 1 = s*x.1 ∧ t 2 = s*x.2 := by
  obtain ⟨_,ht,hx',hy',_⟩ := II2_fiber p s x genuine hs hx
  simp [total,Fin.sum_univ_succ] at ht
  simp [Fin.sum_univ_succ,p] at hx' hy'
  exact ⟨by simpa [add_assoc] using ht,hx',hy'⟩

theorem center (s : ℝ) (hs : 0 < s) : psi p s z = uniform s := by
  obtain ⟨ht,hx,hy⟩ := moments s hs z inside
  change _ = s*(1/3) at hx hy
  funext i
  fin_cases i <;> simp only [uniform,Fin.reduceFinMk] <;> linarith

theorem value (s : ℝ) : F p (uniform s) = s^3/27 := by
  rw [cubic]
  unfold uniform
  ring

theorem area : (edgeFrame p).polarArea z = 27/2 := by
  have h := (II2_fiber p 1 z genuine one_pos inside).2.2.2.2.1
  rw [center _ one_pos,value] at h
  have ha := area_positive genuine inside
  field_simp at h
  linarith

theorem optimal (s : ℝ) (hs : 0 < s) :
    (∀ i, 0 < uniform s i) ∧ total (uniform s) = s ∧
      F p (uniform s) = s^3/27 ∧
      ∀ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i) → total t = s →
        F p t ≤ s^3/27 ∧ (F p t = s^3/27 ↔ t = uniform s) := by
  refine ⟨fun i => div_pos hs (by norm_num),?_,value s,?_⟩
  · simp [total,uniform]
    ring
  intro t ht hm
  rw [total,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at hm
  have et : t 0 + t 1 + t 2 = s := by simpa [add_assoc] using hm
  by_cases he : t = uniform s
  · rw [he,value]
    simp
  have hdiff : t 0 ≠ t 1 ∨ t 1 ≠ t 2 := by
    by_contra! h
    apply he
    funext i
    fin_cases i <;> simp only [uniform,Fin.reduceFinMk] <;> linarith [h.1,h.2]
  let a := t 0
  let b := t 1
  let c := t 2
  have e : 2 * (s^3 - 27 * (a*b*c)) =
      s * ((a-b)^2+(b-c)^2+(c-a)^2) +
      6 * (a*(b-c)^2+b*(c-a)^2+c*(a-b)^2) := by
    rw [← et]
    unfold a b c
    ring
  have d : 0 < (a-b)^2+(b-c)^2+(c-a)^2 := by
    rcases hdiff with h|h
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)) (sq_nonneg _)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
        (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))) (sq_nonneg _)
  have nn : 0 ≤ a*(b-c)^2+b*(c-a)^2+c*(a-b)^2 :=
    add_nonneg (add_nonneg (mul_nonneg (ht _) (sq_nonneg _)) (mul_nonneg (ht _) (sq_nonneg _)))
      (mul_nonneg (ht _) (sq_nonneg _))
  have lt : a*b*c < s^3/27 := by linarith [mul_pos hs d]
  rw [cubic]
  exact ⟨lt.le,iff_of_false lt.ne he⟩

theorem minimum : IsMinOn (edgeFrame p).polarArea {x | (edgeFrame p).Inside x} z ∧
    ∀ x, (edgeFrame p).Inside x →
      IsMinOn (edgeFrame p).polarArea {y | (edgeFrame p).Inside y} x → x = z := by
  have b (x : Pt ℝ) (hx : (edgeFrame p).Inside x) :
      (edgeFrame p).polarArea z ≤ (edgeFrame p).polarArea x ∧
      ((edgeFrame p).polarArea z = (edgeFrame p).polarArea x → x = z) := by
    obtain ⟨hp,ht,hx',hy',hv,_⟩ := II2_fiber p 1 x genuine one_pos hx
    obtain ⟨hle,he⟩ := (optimal 1 one_pos).2.2.2 _ (fun i => (hp i).le) ht
    have ha := area_positive genuine hx
    rw [area]
    constructor
    · rw [hv,div_le_div_iff₀ (by positivity) (by norm_num)] at hle
      linarith
    · intro eq
      have h := he.mp (by rw [hv,← eq]; norm_num)
      rw [h] at hx' hy'
      norm_num [Fin.sum_univ_succ,p,uniform] at hx' hy'
      exact Prod.ext hx'.symm hy'.symm
  refine ⟨fun x hx => (b x hx).1,?_⟩
  intro x hx hm
  exact (b x hx).2 (le_antisymm (b x hx).1 (hm inside))

def cubeRoot : ℝ := (2:ℝ)^((3:ℝ)⁻¹)

theorem cubeRoot_spec : 0 < cubeRoot ∧ cubeRoot^3 = 2 ∧ Irrational cubeRoot := by
  have h : cubeRoot^3 = 2 := by
    simpa [cubeRoot] using Real.rpow_inv_natCast_pow (x := 2) (n := 3) (by norm_num) (by norm_num)
  have hp : 0 < cubeRoot := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨hp,h,irrational_nrt_of_notint_nrt 3 2 (by simpa using h) ?_ (by norm_num)⟩
  rintro ⟨m,hm⟩
  have h1 : 1 < cubeRoot := by
    by_contra! he
    have hh := pow_le_pow_left₀ hp.le he 3
    linarith
  have h2 : cubeRoot < 2 := by
    by_contra! he
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 3
    linarith
  rw [hm] at h1 h2
  norm_cast at h1 h2
  omega

end Strengthening.UnitTri
