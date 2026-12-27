import Mathlib.Tactic.LinearCombination
import Results.ReferenceResidual
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FinCases

noncomputable section
namespace PolarVolumes.TraceRef
open Finset Filter Topology
variable {ι J : Type} [Fintype ι] [Fintype J] [DecidableEq J]

/-- Dual frame equations for a curve in one coordinate direction. -/
structure FrameAt (N : ι → J → ℝ) (w : ℝ → ι → ℝ)
    (Q : ℝ → J → J → ℝ) (X : ℝ → J → ι → ℝ) (k : J) (t : ℝ) : Prop where
  pos : ∀ i, 0 < w t i
  speed : ∀ i, HasDerivAt (fun r => w r i) (w t i * X t k i) t
  dq : ∀ a j, DifferentiableAt ℝ (fun r => Q r a j) t
  dx : ∀ a i, DifferentiableAt ℝ (fun r => X r a i) t
  label : ∀ᶠ r in 𝓝 t, ∀ a i, w r i * X r a i = ∑ j, N i j * Q r a j
  dual : ∀ᶠ r in 𝓝 t, ∀ a j, (∑ i, N i j * X r a i) = if j = a then 1 else 0

variable {N : ι → J → ℝ} {w : ℝ → ι → ℝ}
    {Q : ℝ → J → J → ℝ} {X : ℝ → J → ι → ℝ} {k : J} {t : ℝ}

def velocity {U V : Type} (Y : ℝ → U → V → ℝ) (t : ℝ) (a : U) (j : V) :=
  deriv (fun r => Y r a j) t

lemma FrameAt.ddual (h : FrameAt N w Q X k t) (a j : J) :
    ∑ i, N i j * velocity X t a i = 0 := by
  have d : HasDerivAt (fun r => ∑ i, N i j * X r a i)
      (∑ i, N i j * velocity X t a i) t :=
    HasDerivAt.fun_sum fun i _ => ((h.dx a i).hasDerivAt.const_mul (N i j))
  exact d.unique ((hasDerivAt_const t (if j = a then (1:ℝ) else 0)).congr_of_eventuallyEq
    (h.dual.mono fun r hr => hr a j))

lemma FrameAt.dlabel (h : FrameAt N w Q X k t) (a : J) (i : ι) :
    mixed (w t) (X t a) (X t k) i + w t i * velocity X t a i =
      ∑ j, N i j * velocity Q t a j := by
  have d : HasDerivAt (fun r => ∑ j, N i j * Q r a j)
      (∑ j, N i j * velocity Q t a j) t :=
    HasDerivAt.fun_sum fun j _ => ((h.dq a j).hasDerivAt.const_mul (N i j))
  have he := ((h.speed i).mul (h.dx a i).hasDerivAt).unique
    (d.congr_of_eventuallyEq (h.label.mono fun r hr => hr a i))
  rw [← he]
  unfold mixed velocity
  ring

lemma FrameAt.extract (h : FrameAt N w Q X k t) (a : J) (v : J → ℝ) :
    ∑ i, X t a i * (∑ j, N i j * v j) = v a := by
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, mul_comm (X t a _),← sum_mul,h.dual.self_of_nhds a]
  simp

lemma FrameAt.orthogonal (h : FrameAt N w Q X k t) (a j : J) :
    ∑ i, X t j i * (w t i * velocity X t a i) = 0 := by
  simp_rw [← mul_assoc,mul_comm (X t j _),h.label.self_of_nhds j,sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro b _
  have e := h.ddual a b
  calc
    _ = (∑ i, N i b * velocity X t a i) * Q t j b := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [e,zero_mul]

theorem FrameAt.third (h : FrameAt N w Q X k t) (a j : J) :
    velocity Q t a j = dotSum (X t j) (mixed (w t) (X t a) (X t k)) := by
  rw [← h.extract j (velocity Q t a)]
  simp_rw [← h.dlabel a,mul_add,sum_add_distrib,h.orthogonal a j,add_zero]
  rfl

theorem FrameAt.norm (h : FrameAt N w Q X k t) (a : J) :
    moment (w t) (X t a) = Q t a a := by
  rw [← h.extract a (Q t a)]
  simp_rw [← h.label.self_of_nhds a]
  apply sum_congr rfl
  intro i _
  ring

omit [DecidableEq J] in
lemma kernel_row (d : J → ℝ) (P : J → ι → ℝ) (a : ι → ℝ) (i : ι) :
    row (kernel d P) a i = ∑ j, P j i * dotSum (P j) a / d j := by
  unfold row kernel dotSum
  simp only [div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

variable [DecidableEq ι] {d : J → ℝ}

omit [DecidableEq ι] in
lemma FrameAt.diagonal (h : FrameAt N w Q X k t)
    (hd : ∀ a j, Q t a j = if j = a then d a else 0) (a : J) (i : ι) :
    w t i * X t a i = N i a * d a := by
  rw [h.label.self_of_nhds a i]
  simp [hd]

theorem FrameAt.normal (h : FrameAt N w Q X k t)
    (hd : ∀ a j, Q t a j = if j = a then d a else 0) (hp : ∀ a, 0 < d a)
    (a : J) (i : ι) :
    HasDerivAt (fun r => X r a i)
      (-row (residual (w t) d (X t)) (mixed (w t) (X t a) (X t k)) i) t := by
  have e : w t i * row (kernel d (X t)) (mixed (w t) (X t a) (X t k)) i =
      ∑ j, N i j * velocity Q t a j := by
    rw [kernel_row,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← h.third a j,← mul_div_assoc,← mul_assoc,h.diagonal hd j i]
    have hj := (hp j).ne'
    field_simp
  rw [row_residual _ _ _ h.pos d (X t) i]
  convert (h.dx a i).hasDerivAt using 1
  apply mul_left_cancel₀ (h.pos i).ne'
  have z := h.dlabel a i
  rw [← e] at z
  unfold mixed at z
  change _ = w t i * velocity X t a i
  unfold mixed
  linear_combination -z

theorem FrameAt.fourth_bound (h : FrameAt N w Q X k t)
    (he : ∀ᶠ r in 𝓝 t, FrameAt N w Q X k r)
    (hd : ∀ a j, Q t a j = if j = a then d a else 0) (hp : ∀ a, 0 < d a)
    {C : ℝ} (hc : 0 ≤ C) (hr : ∀ i j, |residual (w t) d (X t) i j| ≤ C) (a : J) :
    |deriv (fun r => velocity Q r a a) t -
       ∑ j, (velocity Q t a j)^2 / d j| ≤ 2 * C * d a * d k := by
  have e : (fun r => velocity Q r a a) =ᶠ[𝓝 t]
      fun r => cubic (w r) (X r a) (X r k) := by
    filter_upwards [he] with r ha
    rw [ha.third a a]
    unfold cubic dotSum mixed
    apply sum_congr rfl
    intro i _
    ring
  have b := reference_cancellation (w := w) (x := fun r => X r a) (y := fun r => X r k)
    d (X t) hc h.pos hr h.speed (h.normal hd hp a) (h.normal hd hp k)
  rw [e.deriv_eq]
  simp_rw [h.third a]
  simpa only [h.norm,hd,ite_true] using b

#print axioms FrameAt.fourth_bound
end PolarVolumes.TraceRef
