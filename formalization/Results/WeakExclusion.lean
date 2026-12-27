import Results.WeakExclusionLimit
import Results.OperatorGraph

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Filter Set Transverse
open scoped Topology ContDiff RealInnerProductSpace

variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [CompleteSpace B]
variable (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W)

theorem eigen_graph {r : ℝ} {x : space hk W hw}
    (hx : ∀ y, energy (J hk W hw) x y = r * ⟪J hk W hw x,J hk W hw y⟫) :
    WeakGraph hk W hw x ((-r) • J hk W hw x) := by
  intro u
  rw [hx,real_inner_smul_left,neg_mul]
  rfl

/-- The Bochner residual tends to zero for a graph approximation to a weak
eigenvector. The sign of the operator is the negative of the energy. -/
theorem residual_limit {r : ℝ} {x : space hk W hw}
    (hx : ∀ y, energy (J hk W hw) x y = r * ⟪J hk W hw x,J hk W hw y⟫)
    (D : tests → L K ℝ) (u : ℕ → tests)
    (hu : Tendsto (fun n => test (A hk) (derivL W hk hw) (u n)) atTop (𝓝 x))
    (hd : Tendsto (fun n => D (u n)) atTop (𝓝 ((-r) • J hk W hw x))) :
    Tendsto (fun n => ‖D (u n)‖^2 - r*‖derivL W hk hw (u n)‖^2) atTop (𝓝 0) := by
  have ha := hx x
  rw [energy_snd hk W hw,real_inner_self_eq_norm_sq] at ha
  have he : ‖(-r) • J hk W hw x‖^2 - r*‖x.val.snd‖^2 = 0 := by
    rw [ha, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  exact he ▸ (hd.norm.pow 2).sub
    ((derivative_limit hk W hw u x hu).norm.pow 2 |>.const_mul r)

/-- Direction I. Operator-graph approximation and a strict weighted
remainder on smooth tests exclude every positive-shift weak eigenvector. -/
theorem approximation_excludes {r : ℝ} {D : tests → L K ℝ} {ρ : Plane → ℝ}
    (hr : 0 < r) (ha : Approximation hk W hw D)
    (hρ : ∀ᵐ q ∂volume.restrict K, 0 < ρ q)
    (hs : SmoothRemainder hk W hw D r ρ)
    (x : space hk W hw)
    (hx : ∀ y, energy (J hk W hw) x y = r * ⟪J hk W hw x,J hk W hw y⟫) : x = 0 := by
  obtain ⟨u,hu,_,hd⟩ := ha _ _ (eigen_graph hk W hw hx)
  have ht := residual_limit hk W hw hx D u hu hd
  have hz : Tendsto (fun n => ∫ q in K, ρ q * ‖derivL W hk hw (u n) q‖^2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ (fun n => (hs _).2)
    exact fun _ => integral_nonneg_of_ae (hρ.mono fun _ hp => mul_nonneg hp.le (sq_nonneg _))
  have hv := weighted_limit_zero hρ (derivative_limit hk W hw u x hu)
    (fun n => (hs (u n)).1) hz
  have he := hx x
  rw [energy_snd hk W hw, hv, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at he
  have hj := (mul_eq_zero.mp he.symm).resolve_left hr.ne'
  have hh := hx x
  rw [energy,hj,sub_zero,mul_zero] at hh
  exact inner_self_eq_zero.mp hh

#print axioms eigen_graph
#print axioms residual_limit
#print axioms approximation_excludes
end PolarVolumes.Linearization.Model
