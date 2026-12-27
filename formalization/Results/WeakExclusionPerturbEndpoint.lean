import Results.WeakExclusionPerturbIdentity
import Results.WeakExclusionPerturbPositive

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set Transverse Sublevel
open scoped ContDiff
variable {φ φ₀ u : Plane → ℝ} {K : Set Plane} {p p₀ : Plane → Plane} {t : ℝ}
variable {B F : Plane → Matrix I I ℝ} {σ : Plane → ℝ}

open PolyCore
variable {d : I → I → poly} {C η : ℝ}

lemma perturb_numbers {E L s T G r b M : ℝ}
    (hC : 1 ≤ C) (he : η ≤ 1/(100*C)) (hs : |s-1| ≤ η)
    (e : -E = s * L + T + G) (hr : 0 ≤ r)
    (ht : T^2 ≤ 16*C^2*η^2*r) (hg : G^2 ≤ 4*M^2*C*b) :
    (E + L)^2 ≤ 1/8 * L^2 + 1/8 * r + (12*M^2*C)*b := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hη := (abs_nonneg _).trans hs
  have hh : C*η ≤ 1/100 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 100*C)).mp he]
  have hl : (s-1)^2 ≤ (1/100:ℝ)^2 := by
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100)]
    linarith only [hs,hh,mul_le_mul_of_nonneg_right hC hη]
  have ht' : 16*C^2*η^2 ≤ 16/10000 := by
    have h : (C*η)^2 ≤ (1/100:ℝ)^2 := by
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (mul_nonneg hc.le hη),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/100)]
      exact hh
    linarith only [h]
  have hsum (a c d : ℝ) : (a+c+d)^2 ≤ 3*(a^2+c^2+d^2) := by
    nlinarith only [sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (c-d)]
  rw [show E + L = -((s-1)*L+T+G) by linarith only [e],neg_sq]
  apply (hsum _ _ _).trans
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg L),sq_nonneg L,
    ht.trans (mul_le_mul_of_nonneg_right ht' hr),hg,hr]

/-- Pointwise relative error in the polynomial perturbation, with a uniform
lower order constant independent of the test polynomial and base point. -/
theorem perturb_endpoint (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    (hF : ∀ x, F (p x) = hm φ x)
    (hd : ∀ y ∈ interior K, ∀ i j, (d i j).val y = (σ y • F y + F y * B y * F y) i j)
    (hC : 1 ≤ C) (he : η ≤ 1/(100*C))
    (hA : ∀ x i j, |F (p x) i j| ≤ C)
    (hB : ∀ x i j, |B (p x) i j| ≤ η)
    (hσ : ∀ x, |σ (p x)-1| ≤ η)
    (sF : ∀ y ∈ K, ∀ i j, ContDiffAt ℝ ∞ (fun q => F q i j) y)
    (sB : ∀ y ∈ K, ∀ i j, ContDiffAt ℝ ∞ (fun q => B q i j) y)
    (sσ : ∀ y ∈ K, ContDiffAt ℝ ∞ σ y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (u : poly) (x : Plane),
    let w := mix φ φ₀ t 0
    let V := lift u.val p
    density w x * ((elliptic d u).val (p x) + weighted w V x)^2 ≤
      1/8*lhs w V x + 1/8*rhs w V x + M*density w x*Q φ x (val V x) := by
  obtain ⟨M,hM⟩ := driftFull_bound P.compact sF sB sσ
  have hc : 0 < C := zero_lt_one.trans_le hC
  refine ⟨12*M^2*C, by positivity, ?_⟩
  intro u x w V
  have hx : p x ∈ K := interior_subset (P.image ▸ mem_range_self x)
  have a := hA x
  rw [hF] at a
  have hu : ∀ q ∈ K, ContDiffAt ℝ ∞ u.val q := fun _ _ => (PolyCore.smooth u).contDiffAt
  have hs := smooth_lift P hφ hu
  have hn := trace_nonneg hφ hp hs.1 hs.2 (transported P hφ hu) x
  have hi := perturb_identity P hφ h₀ hF hd x (sF _ hx) (sB _ hx) (sσ _ hx) u
  have ht := sandwich_bound P hφ hp (PolyCore.smooth u) x a (hB x)
  have hg := drift_square hφ hp x (val V x) a (hM _ hx)
  have hq : 0 ≤ Q w x (val V x) := by
    by_cases hz : val V x = 0
    · simp [hz,Q]
    exact (mix_pos hφ hp h₀ hp₀ P.time 0 x _ hz).le
  have h := perturb_numbers hC he (hσ x) hi hn ht hg
  have hd' := (density_pos w x).le
  apply (mul_le_mul_of_nonneg_left h hd').trans
  change density w x * (1/8 * (weighted w V x)^2 + 1/8 * squareTrace V x +
      12*M^2*C * Q φ x (val V x)) ≤ _
  unfold lhs rhs
  linarith only [mul_nonneg hd' hq]

#print axioms perturb_numbers
#print axioms perturb_endpoint
end PolarVolumes.Gap
