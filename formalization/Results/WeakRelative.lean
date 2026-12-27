import Results.WeakCosine
import Results.WeakApproxMatrix
import Results.WeakRemainder
import Results.OperatorGraphPolynomialForm
import Results.OperatorGraphPolynomialTransfer
import Results.OperatorGraphSmooth
import Results.WeakExclusionPerturbPositive

noncomputable section
namespace PolarVolumes.PolyCore
open Area MeasureTheory Filter Set Transverse Sublevel Gap Linearization Linearization.Model
open scoped Topology ContDiff RealInnerProductSpace

variable {K : Set Plane} {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ) (hp : Positive φ)
    (h₀ : ContDiff ℝ ∞ φ₀) (hp₀ : Positive φ₀)
    (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] E) (hw : Continuous W)
    (hW : ∀ x (α : Plane →L[ℝ] ℝ), ‖W (p x) α‖^2 = Q φ x (fun i => α (Gap.e i)))
    {D : tests → L K ℝ} (hD : PullbackOperator K φ p D)

include P hφ hp in
lemma polynomial_range {F B : Plane → Mat} {d : I → I → poly} {σ : Plane → ℝ}
    (hF : ∀ x, F (p x) = hm φ x)
    (hd : ∀ y ∈ interior K, ∀ i j, (d i j).val y = (σ y • F y + F y * B y * F y) i j)
    {C η : ℝ} (hC : 1 ≤ C) (he : η ≤ 1/(100*C))
    (ha : ∀ x i j, |F (p x) i j| ≤ C)
    (hb : ∀ x i j, |B (p x) i j| ≤ η)
    (hc : ∀ x, |σ (p x)-1| ≤ η)
    (sF : Reg K F) (sB : Reg K B) (sσ : ∀ y ∈ K, ContDiffAt ℝ ∞ σ y)
    (sy : ∀ y ∈ interior K, ∀ i j, B y i j = B y j i)
    (r : ℝ) (hr : 0 < r) :
    DenseRange (fun u => r • massMap P.compact u + massMap P.compact (elliptic d u)) := by
  have hs := elliptic_symmetric P hφ d F B σ sF sB sσ hF hd
    (perturb_symmetric P hφ hF hd sy)
  have hn := elliptic_nonneg P hφ d F B σ sF sB sσ hF hd
    (perturb_positive P hφ hp hF hd hC he ha hb hc)
  obtain ⟨S,hS,hbnd⟩ := elliptic_growth P.compact d
  exact Cosine.dense_shift (elliptic d) (massMap P.compact)
    (massMap_dense P.compact) hs hn hS hbnd hr

include P hφ hp h₀ hp₀ hw hW hD in
set_option maxHeartbeats 1600000 in
lemma relative_bound (d : I → I → poly) {M : ℝ}
    (hpt : ∀ (u : poly) (x : Plane), let w := mix φ φ₀ t 0; let V := Gap.lift u.val p
      Gap.density w x * ((elliptic d u).val (p x) + weighted w V x)^2 ≤
        1/8*lhs w V x + 1/8*rhs w V x + M*Gap.density w x*Q φ x (val V x)) (u : poly) :
    ‖massMap P.compact (elliptic d u) + D (incl u)‖^2 ≤
      1/4 * ‖D (incl u)‖^2 + M*‖derivL W P.compact hw (incl u)‖^2 := by
  let w := mix φ φ₀ t 0
  let V := Gap.lift u.val p
  let Z := massMap P.compact (elliptic d u) + D (incl u)
  let b := fun y => ‖differential W (incl u) y‖^2
  let E₀ := fun s => Gap.density w s * b (p s)
  have mb := change_mass P hφ hp b
  have ib : Integrable E₀ := mb.1.mp
    (((smooth_differential W hw (incl u)).norm.pow 2).continuousOn.integrableOn_compact P.compact)
  have ne : ‖derivL W P.compact hw (incl u)‖^2 = ∫ s, E₀ s :=
    (realize_norm P.compact (differential W) (smooth_differential W hw) (incl u)).trans mb.2
  obtain ⟨il,nl⟩ := pullback_square P hφ hp h₀ hD (incl u)
  obtain ⟨ir,er⟩ := lifted_balance P hφ hp h₀ hp₀ (smooth u) il
  have mz := change_mass P hφ hp (fun y => ‖Z y‖^2)
  have iz := mz.1.mp ((memLp_two_iff_integrable_sq_norm (Lp.memLp Z).aestronglyMeasurable).mp
    (Lp.memLp Z))
  have nz : ‖Z‖^2 = ∫ s, Gap.density w s * ‖Z (p s)‖^2 := by
    apply Eq.trans _ mz.2
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)
  have ae : ∀ᵐ x ∂(volume : Measure Plane),
      Z (p x) = (elliptic d u).val (p x) + weighted w V x := by
    have he : ∀ᵐ y ∂volume.restrict K, Z y = (elliptic d u).val y + D (incl u) y := by
      filter_upwards [Lp.coeFn_add (massMap P.compact (elliptic d u)) (D (incl u)),
        massMap_ae P.compact (elliptic d u)] with y hy hq
      exact hy.trans (congrArg (fun a => a + D (incl u) y) hq)
    filter_upwards [(path_ae P hφ h₀ _).mp he, hD (incl u)] with x hx hz
    rw [hx,hz,← weighted_trace P hφ hp h₀]
    rfl
  change ‖Z‖^2 ≤ _
  rw [nz,ne,nl]
  have i₁ := il.const_mul (1/8)
  have i₂ := ir.const_mul (1/8)
  have h := integral_mono_ae iz ((i₁.add i₂).add (ib.const_mul M)) (by
    filter_upwards [ae] with x hx
    have hu : b (p x) = Q φ x (val V x) := hW x (fderiv ℝ u.val (p x))
    change Gap.density w x * ‖Z (p x)‖^2 ≤
      1/8*lhs w V x + 1/8*rhs w V x + M*(Gap.density w x*b (p x))
    rw [hx,Real.norm_eq_abs,sq_abs,hu,← mul_assoc M]
    exact hpt u x)
  rw [integral_add' (i₁.add i₂) (ib.const_mul M),integral_add' i₁ i₂,
    integral_const_mul,integral_const_mul,integral_const_mul,er] at h
  exact h.trans (by apply le_of_eq; rw [show (incl u).val = u.val from rfl]; ring)

#print axioms polynomial_range
#print axioms relative_bound
end PolarVolumes.PolyCore
