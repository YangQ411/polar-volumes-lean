import Results.OperatorGraphFactor

noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Set Filter Transverse Gap
open scoped Topology ContDiff RealInnerProductSpace
variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [CompleteSpace B] {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}
variable (P : Sublevel.AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
  (h₀ : ContDiff ℝ ∞ φ₀)
variable (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] B) (hw : Continuous W)
    (hq : ∀ x α, ‖W (p x) α‖^2 = Q φ x (fun i => α (e i)))

private def productFlux (w k : Plane → ℝ) (V : VF) : VF :=
  fun i x => density w x * (k x * V i x)

private theorem product_flux_div {w k : Plane → ℝ} {V : VF} (hw : ContDiff ℝ ∞ w)
    (hk : ContDiff ℝ ∞ k) (hv : Smooth V) (x : Plane) :
    Gap.div (productFlux w k V) x = density w x *
      (V 0 x * D 0 k x + V 1 x * D 1 k x + k x * weighted w V x) := by
  have d (i : I) : D i (productFlux w k V i) x =
      density w x * (-3 * D i w x) * (k x * V i x) +
      density w x * (D i k x * V i x + k x * D i (V i) x) := by
    unfold productFlux
    rw [d_mul ((density_smooth hw).differentiable (by simp))
      (diff_mul (hk.differentiable (by simp)) ((hv i).differentiable (by simp))),
      density_D hw,d_mul (hk.differentiable (by simp)) ((hv i).differentiable (by simp))]
  rw [Gap.div,d,d,weighted,Gap.div]
  ring

include P in
private theorem flux_integrable (u v : tests) (i : I) :
    Integrable (productFlux (mix φ φ₀ t 0) (v.val ∘ p) (lift u.val p) i) := by
  have hc : Continuous (fun y => v.val y * D i u.val y) :=
    (tests_smooth v).continuous.mul (D_inf (tests_smooth u) i).continuous
  obtain ⟨C,hC⟩ := P.compact.exists_bound_of_continuousOn hc.continuousOn
  exact small_times (field_mass P) (fun x => (density_pos _ _).le)
    (hc.comp P.smooth.continuous) (C:=C)
    (fun x => hC (p x) (interior_subset (P.image ▸ mem_range_self x)))

include P hφ h₀ in
theorem mass_ae (u : tests) :
    ∀ᵐ x ∂(volume : Measure Plane), (A P.compact u) (p x) = u.val (p x) :=
  (path_ae P hφ h₀ (fun y => (A P.compact u) y = u.val y)).mp
    (realize_ae P.compact tests.subtype (fun a => (tests_smooth a).continuous) u)

include P hφ h₀ in
theorem deriv_ae (u : tests) :
    ∀ᵐ x ∂(volume : Measure Plane), (derivL W P.compact hw u) (p x) =
      differential W u (p x) :=
  (path_ae P hφ h₀ (fun y => (derivL W P.compact hw u) y = differential W u y)).mp
    (realize_ae P.compact (differential W) (smooth_differential W hw) u)

include P hφ hp h₀ hw hq in
theorem pullback_testGraph {L₀ : tests → L K ℝ} (hL : PullbackOperator K φ p L₀) :
    TestGraph P.compact W hw L₀ := by
  intro u v
  let w := mix φ φ₀ t 0
  let V := lift u.val p
  let F := productFlux w (v.val ∘ p) V
  let d := derivL W P.compact hw
  let f (y : Plane) := inner ℝ ((d u) y) ((d v) y) + inner ℝ ((L₀ u) y) ((A P.compact v) y)
  have hw' := mix_smooth hφ h₀ t 0
  have hv := (smooth_lift P hφ (T:=u.val) (fun _ _ => (tests_smooth u).contDiffAt)).2
  have hk := (smooth_lift P hφ (T:=v.val) (fun _ _ => (tests_smooth v).contDiffAt)).1
  have ha : (fun x => density w x * f (p x)) =ᵐ[volume] Gap.div F := by
    filter_upwards [mass_ae P hφ h₀ v,deriv_ae P hφ h₀ W hw u,deriv_ae P hφ h₀ W hw v,
      hL u] with x hv₀ hu' hv' hL'
    dsimp only [f,d,F,V,w]
    rw [hu',hv',hv₀,hL',← weighted_trace P hφ hp h₀,Real.inner_apply,
      test_pairing P hφ W hq,product_flux_div hw' hk hv]
    rw [Function.comp_apply,mul_comm (weighted _ _ x)]
  have hi := L2.integrable_inner (𝕜:=ℝ) (d u) (d v)
  have hj := L2.integrable_inner (𝕜:=ℝ) (L₀ u) (A P.compact v)
  have hf := ((path_integrable P hφ f).mp (hi.add hj)).congr ha
  have hc : Smooth F := fun i => (density_smooth hw').mul (hk.mul (hv i))
  have he : (∫ y in K, f y) = 0 := by
    rw [path_integral P hφ,integral_congr_ae ha]
    exact integrated_div hc (flux_integrable P u v) hf
  rw [J,test_energy]
  change -⟪d u,d v⟫ = ⟪L₀ u,A P.compact v⟫
  rw [L2.inner_def,L2.inner_def]
  unfold f at he
  rw [integral_add hi hj] at he
  linarith only [he]

include P hφ hp h₀ hw hq in
theorem smooth_operator :
    ∃ D : tests → L K ℝ, PullbackOperator K φ p D ∧ TestGraph P.compact W hw D := by
  obtain ⟨D,hD⟩ := exists_pullback P hφ hp h₀ W hw hq
  exact ⟨D,hD,pullback_testGraph P hφ hp h₀ W hw hq hD⟩

#print axioms pullback_testGraph
#print axioms smooth_operator
end PolarVolumes.Linearization.Model