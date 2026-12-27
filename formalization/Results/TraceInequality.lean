import Results.TraceFormula
noncomputable section
namespace PolarVolumes.RealTrace
open Area Gap Filter Topology
open scoped ContDiff

variable {x : Plane} {i : I} {f g : Plane → ℝ} {a b c d e w : ℝ}

variable {p q : ℝ}

lemma square_control {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (a b c u v w : ℝ) :
    (u+w-p*a-q*c)^2 / (p+q) ≤
      (u^2/p+v^2/q) + (v^2/p+w^2/q) +
      (p*(a^2+b^2)+q*(b^2+c^2)) - 2*(a*u+2*b*v+c*w) := by
  have h : 0 < p+q := add_pos hp hq
  have e : (u^2/p+v^2/q) + (v^2/p+w^2/q) +
      (p*(a^2+b^2)+q*(b^2+c^2)) - 2*(a*u+2*b*v+c*w) -
      (u+w-p*a-q*c)^2 / (p+q) =
      (q*(u-p*a)-p*(w-q*c))^2 / (p*q*(p+q)) +
        (v-p*b)^2 / p + (v-q*b)^2 / q := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [e]
  positivity

def excess (f g : Plane → ℝ) (x : Plane) (p q : ℝ) (k : I) :=
  let a := cubic f x k 0 0
  let b := cubic f x k 0 1
  let c := cubic f x k 1 1
  let u := cubic g x k 0 0
  let v := cubic g x k 0 1
  let w := cubic g x k 1 1
  fourth g x k 0 + fourth g x k 1 + (p*(a^2+b^2)+q*(b^2+c^2)) -
    2*(a*u+2*b*v+c*w) - (u+w-p*a-q*c)^2/(p+q)

def RefBound (g : Plane → ℝ) (x : Plane) (p q C : ℝ) :=
  ∀ i k : I, -C * Hess g x i i * Hess g x k k ≤
    fourth g x k i - (cubic g x k i 0)^2/p - (cubic g x k i 1)^2/q

lemma excess_bound (hg : ContDiff ℝ ∞ g) (d : Normal g x p q)
    (hp : 0 < p) (hq : 0 < q) {C : ℝ} (h : RefBound g x p q C) (f : Plane → ℝ) (k : I) :
    -C * (p+q) * Hess g x k k ≤ excess f g x p q k := by
  have h0 := h 0 k
  have h1 := h 1 k
  rw [show Hess g x 0 0 = p from d.fst] at h0
  rw [show Hess g x 1 1 = q from d.snd,cubic_symm hg x k 1 0] at h1
  unfold excess
  dsimp only
  linarith only [h0,h1,square_control hp hq (cubic f x k 0 0) (cubic f x k 0 1)
    (cubic f x k 1 1) (cubic g x k 0 0) (cubic g x k 0 1) (cubic g x k 1 1)]

lemma lap_normal (h : Normal f x 1 1) (g : Plane → ℝ) :
    lap f g x = Hess g x 0 0 + Hess g x 1 1 := by
  simp [lap,determinant,show Hess f x 0 0 = 1 from h.fst,
    show Hess f x 1 1 = 1 from h.snd,show Hess f x 0 1 = 0 from h.mix]

set_option maxHeartbeats 1800000 in
theorem log_trace_identity (hf : ContDiff ℝ ∞ f) (hpf : Positive f)
    (hg : ContDiff ℝ ∞ g) (h : Normal f x 1 1) (d : Normal g x p q)
    (hp : 0 < p) (hq : 0 < q) :
    lap f (fun y => Real.log (lap f g y)) x * (p+q) =
      excess f g x p q 0 + excess f g x p q 1 -
      p * Hess (fun y => Real.log (determinant f y)) x 0 0 -
      q * Hess (fun y => Real.log (determinant f y)) x 1 1 := by
  have hn := (add_pos hp hq).ne'
  have ec : cubic f x 1 0 1 = cubic f x 0 1 1 := by
    rw [cubic_symm hf x 1 0 1,cubic_swap hf x 1 1 0]
  rw [lap_normal h,(trace_jet hf hpf hg h d 0).log_second hn,
    (trace_jet hf hpf hg h d 1).log_second hn,add_mul,
    div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn,
    log_det_jet hf h 0,log_det_jet hf h 1]
  simp only [excess,ec,cubic_swap hf x 1 0 0,fourth_swap hf x 1 0]
  ring

theorem trace_log_bound (hf : ContDiff ℝ ∞ f) (hpf : Positive f)
    (hg : ContDiff ℝ ∞ g) (h : Normal f x 1 1) (d : Normal g x p q)
    (hp : 0 < p) (hq : 0 < q) {C K : ℝ} (hk : 0 ≤ K) (hr : RefBound g x p q C)
    (hu : ∀ i : I, Hess (fun y => Real.log (determinant f y)) x i i ≤ K * Hess g x i i) :
    -(C+K) * lap f g x ≤ lap f (fun y => Real.log (lap f g y)) x := by
  have h0 := excess_bound hg d hp hq hr f 0
  have h1 := excess_bound hg d hp hq hr f 1
  have u0 := hu 0
  have u1 := hu 1
  rw [show Hess g x 0 0 = p from d.fst] at h0 u0
  rw [show Hess g x 1 1 = q from d.snd] at h1 u1
  apply (mul_le_mul_iff_left₀ (add_pos hp hq)).mp
  rw [log_trace_identity hf hpf hg h d hp hq,(trace_jet hf hpf hg h d 0).zeroth]
  linarith only [h0,h1,mul_le_mul_of_nonneg_left u0 hp.le,mul_le_mul_of_nonneg_left u1 hq.le,
    mul_nonneg hk (mul_nonneg hp.le hq.le)]

#print axioms square_control
#print axioms excess_bound
#print axioms log_trace_identity
#print axioms trace_log_bound
end PolarVolumes.RealTrace
