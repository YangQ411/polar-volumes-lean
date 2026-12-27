import Results.LinkChart
import Results.FaceMonoid
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace PolarVolumes.Reduction.Patch
open Set
open PentagonToric (Vec det)
open scoped Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec}

namespace Balance

def kernel (v : ι → Vec) : Set (ι → ℝ) :=
  {d | ∀ r ∈ rowSpace v, ∑ k, r k * d k = 0}

theorem kernel_closed : IsClosed (kernel v) := by
  unfold kernel
  simp only [ofPred_forall]
  exact isClosed_iInter fun r => isClosed_iInter fun _ =>
    isClosed_eq (by fun_prop) continuous_const

theorem kernel_zero : (0 : ι → ℝ) ∈ kernel v := fun r _ => by simp

theorem kernel_line {d e : ι → ℝ} (hd : d ∈ kernel v) (he : e ∈ kernel v) (t : ℝ) :
    d + t • e ∈ kernel v := by
  intro r hr
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    hd r hr,zero_add]
  simp_rw [mul_left_comm (r _) t]
  rw [← Finset.mul_sum,he r hr,mul_zero]

variable (p : Patch v)

theorem rowA : p.A ∈ rowSpace v := det_row v _ _
theorem rowB : p.B ∈ rowSpace v := (rowSpace v).neg_mem (det_row v _ _)
theorem rowC : p.C ∈ rowSpace v := det_row v _ _

theorem A_i : p.A p.i = 1 := by simp [A,p.basis]
theorem A_j : p.A p.j = 0 := by simp [A,det]; ring
theorem B_i : p.B p.i = 0 := by simp [B,det]; ring
theorem B_j : p.B p.j = 1 := by
  have h : det (v p.j) (v p.i) p.w = -1 := by rw [← p.basis]; unfold det; ring
  simp [B,h]
theorem C_i : p.C p.i = 0 := by simp [C,det]; ring
theorem C_j : p.C p.j = 0 := by simp [C,det]; ring

def δ (k : ι) : ι → ℝ := fun l => if k = l then 1 else 0

theorem testδ (r : ι → ℝ) (k : ι) : ∑ l, r l * δ k l = r k := by
  simp [δ,mul_ite]

/-- The linear functional measuring deviation from the row interpolant. -/
def probe (k : ι) : ι → ℝ :=
  fun l => δ k l - δ p.i l * p.A k - δ p.j l * p.B k -
    (1 - δ p.i l * (∑ s, p.A s) - δ p.j l * (∑ s, p.B s)) * (p.C k / ∑ s, p.C s)

theorem eval_probe (r : ι → ℝ) (k : ι) :
    ∑ l, r l * probe p k l = r k - p.lift (r p.i) (r p.j) (∑ s, r s) k := by
  simp only [probe,mul_sub,← mul_assoc,mul_one,Finset.sum_sub_distrib,← Finset.sum_mul,testδ]
  simp only [lift,twoplane,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

include p in
theorem row_of_kernel (r : ι → ℝ)
    (h : ∀ d ∈ kernel v, ∑ l, r l * d l = 0) : r ∈ rowSpace v := by
  suffices r = p.lift (r p.i) (r p.j) (∑ s, r s) by
    rw [this]
    exact p.lift_row _ _ _
  funext k
  apply sub_eq_zero.mp
  rw [← eval_probe]
  apply h
  intro w hw
  rw [eval_probe,p.lift_unique _ hw,sub_self]

def potential (x : ι → ℂ) (d : ι → ℝ) : ℝ :=
  ∑ k, squared x k * Real.exp (2*d k)

theorem pot_cont (x : ι → ℂ) : Continuous (potential x) := by
  unfold potential
  fun_prop

def sublevel (v : ι → Vec) (x : ι → ℂ) :=
  kernel v ∩ {d | potential x d ≤ potential x 0}

theorem sublevel_closed (x : ι → ℂ) : IsClosed (sublevel v x) :=
  kernel_closed.inter (isClosed_le (pot_cont x) continuous_const)

def upper (x : ι → ℂ) (k : ι) := potential x 0 / squared x k

theorem upper_bound {x : ι → ℂ} {d : ι → ℝ} (hd : d ∈ sublevel v x)
    {k : ι} (hx : x k ≠ 0) : d k ≤ upper x k := by
  have h : 0 < squared x k := pow_pos (norm_pos_iff.mpr hx) 2
  have h' : d k ≤ Real.exp (2*d k) := by
    rcases le_total (d k) 0 with hk|hk
    · exact hk.trans (Real.exp_pos _).le
    · linarith [Real.add_one_le_exp (2*d k)]
  rw [upper,le_div_iff₀ h,mul_comm]
  exact (mul_le_mul_of_nonneg_left h' h.le).trans ((Finset.single_le_sum
    (f := fun j => squared x j * Real.exp (2*d j))
    (fun j _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (Finset.mem_univ k)).trans hd.2)

def offBound (x : ι → ℂ) (k : ι) : ℝ :=
  |upper x k| + |(∑ l, p.C l * upper x l) / p.C k|

variable (hc : ∀ k, k ≠ p.i → k ≠ p.j → 0 < p.C k)
    (x : ι → ℂ) (hx : ∀ k, k ≠ p.i → k ≠ p.j → x k ≠ 0)

include hc hx in
theorem off_bound {d : ι → ℝ} (hd : d ∈ sublevel v x)
    {k : ι} (hi : k ≠ p.i) (hj : k ≠ p.j) : |d k| ≤ offBound p x k := by
  have h (l : ι) : 0 ≤ (upper x l - d l) * p.C l := by
    by_cases ei : l = p.i
    · rw [ei,C_i,mul_zero]
    by_cases ej : l = p.j
    · rw [ej,C_j,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (upper_bound hd (hx l ei ej))) (hc l ei ej).le
  have hs : (upper x k - d k) * p.C k ≤ ∑ l, p.C l * upper x l := by
    refine (Finset.single_le_sum (f := fun l => (upper x l - d l) * p.C l)
      (fun l _ => h l) (Finset.mem_univ k)).trans_eq ?_
    simp_rw [mul_comm _ (p.C _),mul_sub]
    rw [Finset.sum_sub_distrib,hd.1 _ (rowC p),sub_zero]
  have hlow := (le_div_iff₀ (hc k hi hj)).mpr hs
  unfold offBound
  apply abs_le.mpr
  have h1 := le_abs_self ((∑ l, p.C l * upper x l) / p.C k)
  have h2 := neg_le_abs (upper x k)
  have h3 := le_abs_self (upper x k)
  constructor <;> linarith [upper_bound hd (hx k hi hj),abs_nonneg
    ((∑ l, p.C l * upper x l) / p.C k)]

def specialBound (k : ι) (r : ι → ℝ) : ℝ :=
  ∑ l, |δ k l - r l| * offBound p x l

include hc hx in
theorem special_bound {d : ι → ℝ} (hd : d ∈ sublevel v x)
    (k : ι) (r : ι → ℝ) (hr : r ∈ rowSpace v)
    (hi : δ k p.i = r p.i) (hj : δ k p.j = r p.j) :
    |d k| ≤ specialBound p x k r := by
  have he : d k = ∑ l, (δ k l - r l) * d l := by
    simp only [sub_mul, Finset.sum_sub_distrib,hd.1 r hr,sub_zero]
    simpa only [mul_comm] using (testδ d k).symm
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro l _
  by_cases ei : l = p.i
  · simp [ei,hi]
  by_cases ej : l = p.j
  · simp [ej,hj]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (off_bound p hc x hx hd ei ej) (abs_nonneg _)

def bound (k : ι) : ℝ :=
  if k = p.i then specialBound p x p.i p.A
  else if k = p.j then specialBound p x p.j p.B
  else offBound p x k

include hc hx in
theorem full_bound {d : ι → ℝ} (hd : d ∈ sublevel v x) (k : ι) :
    |d k| ≤ bound p x k := by
  unfold bound
  split_ifs with hi hj
  · subst k
    exact special_bound p hc x hx hd p.i p.A (rowA p)
      (by simp [δ,A_i]) (by simp [δ,p.ne,A_j])
  · subst k
    exact special_bound p hc x hx hd p.j p.B (rowB p)
      (by simp [δ,p.ne.symm,B_i]) (by simp [δ,B_j])
  exact off_bound p hc x hx hd hi hj

include hc hx in
theorem compact : IsCompact (sublevel v x) := by
  refine (isCompact_Icc (a := -bound p x) (b := bound p x)).of_isClosed_subset
    (sublevel_closed x) ?_
  intro d hd
  exact ⟨fun k => (abs_le.mp (full_bound p hc x hx hd k)).1,
    fun k => (abs_le.mp (full_bound p hc x hx hd k)).2⟩

include hc hx in
theorem minimum : ∃ d ∈ kernel v, IsMinOn (potential x) (kernel v) d := by
  have h0 : (0 : ι → ℝ) ∈ sublevel v x := ⟨kernel_zero,le_refl (potential x 0)⟩
  obtain ⟨d,hd,hm⟩ := (compact p hc x hx).exists_isMinOn ⟨0,h0⟩ (pot_cont x).continuousOn
  refine ⟨d,hd.1,?_⟩
  intro e he
  rcases le_total (potential x e) (potential x 0) with h|h
  · exact hm ⟨he,h⟩
  exact hd.2.trans h


def scaled (x : ι → ℂ) (d : ι → ℝ) : ι → ℂ :=
  fun k => (Real.exp (d k) : ℂ) * x k

omit [Fintype ι] in
theorem scaled_sq (x : ι → ℂ) (d : ι → ℝ) (k : ι) :
    squared (scaled x d) k = squared x k * Real.exp (2*d k) := by
  simp [squared,scaled,mul_pow,
    two_mul,Real.exp_add]
  ring

theorem derivative (x : ι → ℂ) (d e : ι → ℝ) :
    HasDerivAt (fun t : ℝ => potential x (d + t • e))
      (2 * ∑ k, squared (scaled x d) k * e k) 0 := by
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum (A := fun k (t : ℝ) =>
    squared x k * Real.exp (2 * (d k + t * e k)))
  intro k _
  have h : HasDerivAt (fun t : ℝ => 2 * (d k + t * e k)) (2 * (1 * e k)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const (e k)).const_add (d k)).const_mul 2
  convert h.exp.const_mul (squared x k) using 1
  rw [scaled_sq,zero_mul,add_zero]
  ring

theorem vanishing {x : ι → ℂ} {d : ι → ℝ} (hd : d ∈ kernel v)
    (hm : IsMinOn (potential x) (kernel v) d) (e : ι → ℝ) (he : e ∈ kernel v) :
    ∑ k, squared (scaled x d) k * e k = 0 := by
  have h : IsLocalMin (fun t : ℝ => potential x (d + t • e)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simp only [zero_smul,add_zero]
    exact hm (kernel_line hd he t)
  exact (mul_eq_zero.mp (h.hasDerivAt_eq_zero (derivative x d e))).resolve_left (by norm_num)

end Balance

open Balance in
/-- Every complex orbit on this patch meets the zero level of the kernel moment map. -/
theorem moment_balance (p : Patch v)
    (hc : ∀ k, k ≠ p.i → k ≠ p.j → 0 < p.C k)
    (x : ι → ℂ) (hx : ∀ k, k ≠ p.i → k ≠ p.j → x k ≠ 0) :
    ∃ d : ι → ℝ, (∀ l : Fin 3, ∑ k, (rays v k l : ℝ) * d k = 0) ∧
      squared (fun k => (Real.exp (d k) : ℂ) * x k) ∈ rowSpace v := by
  obtain ⟨d,hd,hm⟩ := minimum p hc x hx
  refine ⟨d,fun l => hd _ (Submodule.subset_span (mem_range_self l)),?_⟩
  exact row_of_kernel p (squared (scaled x d)) (vanishing hd hm)

#print axioms Balance.compact
#print axioms Balance.row_of_kernel
#print axioms Balance.derivative
#print axioms moment_balance
end PolarVolumes.Reduction.Patch

