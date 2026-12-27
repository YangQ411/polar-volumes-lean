import Results.TraceInequality
noncomputable section
namespace PolarVolumes.RealTrace
open Area Gap Filter Topology
open scoped ContDiff

variable {x : Plane} {i : I} {f g : Plane → ℝ} {a b c d e w : ℝ}


variable {p q C : ℝ}

def AbsRefBound (g : Plane → ℝ) (x : Plane) (p q C : ℝ) :=
  ∀ i k : I, |fourth g x k i - (cubic g x k i 0)^2/p - (cubic g x k i 1)^2/q| ≤
    C * Hess g x i i * Hess g x k k

lemma AbsRefBound.lower (hr : AbsRefBound g x p q C) : RefBound g x p q C := by
  intro i k
  simpa only [neg_mul] using (abs_le.mp (hr i k)).1

lemma reference_log_det (hg : ContDiff ℝ ∞ g) (d : Normal g x p q)
    (hp : 0 < p) (hq : 0 < q) (k : I) :
    Hess (fun y => Real.log (determinant g y)) x k k =
      (fourth g x k 0 - (cubic g x k 0 0)^2/p - (cubic g x k 0 1)^2/q)/p +
      (fourth g x k 1 - (cubic g x k 1 0)^2/p - (cubic g x k 1 1)^2/q)/q := by
  have u := jet_self (entry_smooth hg 0 0) x k
  have v := jet_self (entry_smooth hg 0 1) x k
  have w := jet_self (entry_smooth hg 1 1) x k
  rw [d.fst] at u
  rw [d.mix] at v
  rw [d.snd] at w
  have r := (u.mul w).sub (v.mul v)
  have he : (fun y => entry g 0 0 y * entry g 1 1 y - entry g 0 1 y * entry g 0 1 y) =
      determinant g := by funext y; simp [entry,determinant,sq]
  rw [he] at r
  simp only [zero_mul,mul_zero,sub_zero] at r
  rw [r.log_second (mul_pos hp hq).ne',cubic_symm hg x k 1 0]
  unfold fourth cubic
  field_simp
  ring

theorem reference_log_bound (hg : ContDiff ℝ ∞ g) (d : Normal g x p q)
    (hp : 0 < p) (hq : 0 < q) (hr : AbsRefBound g x p q C) (k : I) :
    |Hess (fun y => Real.log (determinant g y)) x k k| ≤ (2*C)*Hess g x k k := by
  have e (i : I) := abs_le.mp (hr i k)
  have a := e 0
  have b := e 1
  rw [show Hess g x 0 0 = p from d.fst] at a
  rw [show Hess g x 1 1 = q from d.snd] at b
  rw [reference_log_det hg d hp hq]
  have u := div_le_div_of_nonneg_right a.2 hp.le
  have v := div_le_div_of_nonneg_right b.2 hq.le
  have z := div_le_div_of_nonneg_right a.1 hp.le
  have w := div_le_div_of_nonneg_right b.1 hq.le
  have ep : C * p * Hess g x k k / p = C * Hess g x k k := by field_simp
  have eq : C * q * Hess g x k k / q = C * Hess g x k k := by field_simp
  rw [ep] at u
  rw [eq] at v
  rw [neg_div,ep] at z
  rw [neg_div,eq] at w
  exact abs_le.mpr ⟨by linarith only [z,w],by linarith only [u,v]⟩

lemma smooth_log_det (hg : ContDiff ℝ ∞ g) (hpg : Positive g) :
    ContDiff ℝ ∞ (fun y => Real.log (determinant g y)) := by
  have h : ContDiff ℝ ∞ (determinant g) :=
    ((entry_smooth hg 0 0).mul (entry_smooth hg 1 1)).sub ((entry_smooth hg 0 1).pow 2)
  exact h.log (fun y => (positive_det hg hpg y).2.ne')

lemma path_log_eq (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hpg : Positive g)
    {σ t c : ℝ} (he : ∀ y, Real.log (determinant f y) =
      (1-σ)*Real.log (determinant g y) - 3*σ*(t*f y + (1-t)*g y)+c) (x : Plane) (k : I) :
    Hess (fun y => Real.log (determinant f y)) x k k =
      (1-σ)*Hess (fun y => Real.log (determinant g y)) x k k -
      3*σ*(t*Hess f x k k + (1-t)*Hess g x k k) := by
  have hc : Jet x k (fun _ => c) c 0 0 :=
    ⟨contDiff_const,rfl,by simp [D],by unfold D; simp⟩
  have r := (((jet_self (smooth_log_det hg hpg) x k).scale (1-σ)).sub
    ((((jet_self hf x k).scale t).add ((jet_self hg x k).scale (1-t))).scale (3*σ))).add hc
  have e := r.second
  rw [← (show (fun y => Real.log (determinant f y)) =
      (fun y => (1-σ)*Real.log (determinant g y) - 3*σ*(t*f y + (1-t)*g y)+c) from funext he),
    add_zero] at e
  exact e

/-- Set σ to the first path parameter and t to zero on path I.
On path II put σ = 1 and use the second parameter as t. -/
theorem path_trace_bound (hf : ContDiff ℝ ∞ f) (hpf : Positive f)
    (hg : ContDiff ℝ ∞ g) (hpg : Positive g) (h : Normal f x 1 1) (d : Normal g x p q)
    (hp : 0 < p) (hq : 0 < q) {C σ t c : ℝ} (hc : 0 ≤ C) (hr : AbsRefBound g x p q C)
    (hs : σ ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ y, Real.log (determinant f y) =
      (1-σ)*Real.log (determinant g y) - 3*σ*(t*f y + (1-t)*g y)+c) :
    -(3*C)*lap f g x ≤ lap f (fun y => Real.log (lap f g y)) x := by
  have hu (i : I) : Hess (fun y => Real.log (determinant f y)) x i i ≤
      2*C * Hess g x i i := by
    have a : 0 ≤ Hess f x i i := by
      fin_cases i
      · exact le_trans zero_le_one h.fst.ge
      · exact le_trans zero_le_one h.snd.ge
    have b : 0 ≤ Hess g x i i := by
      fin_cases i
      · exact hp.le.trans d.fst.ge
      · exact hq.le.trans d.snd.ge
    have h0 := reference_log_bound hg d hp hq hr i
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp h0).2 (sub_nonneg.mpr hs.2)
    have h2 := mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc) b)
      (sub_le_self 1 hs.1)
    rw [path_log_eq hf hg hpg he]
    refine (sub_le_self _ ?_).trans (h1.trans h2)
    exact mul_nonneg (mul_nonneg (by norm_num) hs.1)
      (add_nonneg (mul_nonneg ht.1 a) (mul_nonneg (sub_nonneg.mpr ht.2) b))
  rw [show 3*C = C+2*C by ring]
  exact trace_log_bound hf hpf hg h d hp hq (by positivity) hr.lower hu

#print axioms reference_log_bound
#print axioms path_log_eq
#print axioms path_trace_bound
end PolarVolumes.RealTrace
