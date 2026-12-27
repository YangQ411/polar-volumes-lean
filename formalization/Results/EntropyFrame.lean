import Results.ReferenceMatrix
import Results.TraceFormula

noncomputable section
namespace PolarVolumes.TraceRef
open Finset Filter Topology Area Gap RealTrace
open scoped ContDiff
variable {ι : Type} [Fintype ι]

def line (s : Plane) (a : I) (r : ℝ) : Plane := s + r • e a

lemma line_der (s : Plane) (a : I) (r : ℝ) : HasDerivAt (line s a) (e a) r := by
  simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const (e a)).const_add s

lemma line_D {f : Plane → ℝ} (h : Differentiable ℝ f) (s : Plane) (a : I) (r : ℝ) :
    HasDerivAt (fun t => f (line s a t)) (D a f (line s a r)) r :=
  (h _).hasFDerivAt.comp_hasDerivAt r (line_der s a r)

variable (N : Matrix ι I ℝ) (c : ι → ℝ) (g : Plane → ℝ)

def ell (s : Plane) (i : ι) := c i + ∑ j, N i j * D j g s

def slope (s : Plane) (a : I) (i : ι) := (∑ j, N i j * Hess g s a j) / ell N c g s i

structure Entropy : Prop where
  smooth : ContDiff ℝ ∞ g
  positive : ∀ s i, 0 < ell N c g s i
  inverse : ∀ s j, ∑ i, N i j * (1 + Real.log (ell N c g s i)) = s j

variable {N c g}

lemma Entropy.label (h : Entropy N c g) (s : Plane) (a : I) (i : ι) :
    ell N c g s i * slope N c g s a i = ∑ j, N i j * Hess g s a j := by
  rw [slope,mul_div_cancel₀ _ (h.positive s i).ne']

lemma Entropy.speed (h : Entropy N c g) (s : Plane) (a : I) (r : ℝ) (i : ι) :
    HasDerivAt (fun t => ell N c g (line s a t) i)
      (ell N c g (line s a r) i * slope N c g (line s a r) a i) r := by
  rw [h.label]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro j _
  unfold Hess
  rw [commute h.smooth (line s a r) j a]
  exact (line_D (D_diff h.smooth j) s a r).const_mul _

lemma Entropy.dual (h : Entropy N c g) (s : Plane) (a j : I) :
    ∑ i, N i j * slope N c g s a i = if j = a then 1 else 0 := by
  have hx (i : ι) : HasDerivAt (fun t => N i j * (1 + Real.log (ell N c g (line s a t) i)))
      (N i j * slope N c g s a i) 0 := by
    have h1 := (h.speed s a 0 i).log (h.positive _ i).ne'
    have h0 : line s a 0 = s := by simp [line]
    rw [h0,mul_div_cancel_left₀ _ (h.positive s i).ne'] at h1
    exact (h1.const_add _).const_mul _
  have hsum : HasDerivAt
      (fun t => ∑ i, N i j * (1 + Real.log (ell N c g (line s a t) i)))
      (∑ i, N i j * slope N c g s a i) 0 := HasDerivAt.fun_sum fun i _ => hx i
  simp_rw [h.inverse] at hsum
  have e1 : e a j = if j = a then 1 else 0 := by simp [e,Pi.single_apply]
  rw [← e1]
  exact hsum.unique (by
    simpa only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using
      ((hasDerivAt_mul_const (e a j) (x := (0:ℝ))).const_add (s j)))

lemma Entropy.frames (h : Entropy N c g) (s : Plane) (k : I) (t : ℝ) :
    FrameAt N (fun r => ell N c g (line s k r)) (fun r => Hess g (line s k r))
      (fun r => slope N c g (line s k r)) k t := by
  have d (a j : I) : DifferentiableAt ℝ (fun r => Hess g (line s k r) a j) t :=
    (line_D ((entry_smooth h.smooth a j).differentiable (by simp)) s k t).differentiableAt
  refine ⟨h.positive _,h.speed s k t,d,?_,Eventually.of_forall fun r => h.label _,
    Eventually.of_forall fun r => h.dual _⟩
  intro a i
  apply DifferentiableAt.div _ (h.speed s k t i).differentiableAt (h.positive _ _).ne'
  exact DifferentiableAt.fun_sum fun j _ => (d a j).const_mul _

lemma line_velocity (hg : ContDiff ℝ ∞ g) (s : Plane) (k a j : I) (r : ℝ) :
    velocity (fun t => Hess g (line s k t)) r a j = RealTrace.cubic g (line s k r) k a j :=
  (line_D ((entry_smooth hg a j).differentiable (by simp)) s k r).deriv

variable [DecidableEq ι]

theorem Entropy.curvature (h : Entropy N c g) (s : Plane) {p q : ℝ} (hd : Normal g s p q)
    (hp : 0 < p) (hq : 0 < q) {C : ℝ} (hc : 0 ≤ C)
    (hr : ∀ i j, |Residual.R N (ell N c g s) i j| ≤ C) (a k : I) :
    |RealTrace.fourth g s k a - (RealTrace.cubic g s k a 0)^2 / p -
      (RealTrace.cubic g s k a 1)^2 / q| ≤ (2*C) * Hess g s a a * Hess g s k k := by
  let d : I → ℝ := ![p,q]
  have ep : ∀ i, 0 < d i := by intro i; fin_cases i <;> [exact hp;exact hq]
  have h0 : line s k 0 = s := by simp [line]
  have e : ∀ i j : I, Hess g (line s k 0) i j = if j = i then d i else 0 := by
    rw [h0]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hd.fst
    · exact hd.mix
    · change D 0 (D 1 g) s = 0
      rw [commute h.smooth]
      exact hd.mix
    · exact hd.snd
  have a1 := (h.frames s k 0).matrix_bound (Eventually.of_forall (h.frames s k)) e ep hc
    (by rw [h0]; exact hr) a
  have ed : deriv (fun r => velocity (fun t => Hess g (line s k t)) r a a) 0 =
      RealTrace.fourth g s k a := by
    simp_rw [line_velocity h.smooth]
    have b := (line_D (D_diff (entry_smooth h.smooth a a) k) s k 0).deriv
    simp only [h0] at b
    exact b
  rw [ed,Fin.sum_univ_two,line_velocity h.smooth,line_velocity h.smooth,h0] at a1
  have em (i : I) : Hess g s i i = d i := by simpa only [h0,ite_true] using e i i
  rw [em a,em k,sub_sub]
  exact a1

#print axioms Entropy.curvature
end PolarVolumes.TraceRef
