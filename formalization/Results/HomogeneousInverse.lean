import Results.HomogeneousForm
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 7000
variable {V : Set Z}

variable {C : Z → Block} {M a s : ℝ}

theorem on_core {b : Form V} {u : Ambient V} (h : ∀ v : zeroSpace V,
    v.val ∈ Core V → b u v = 0) : b u = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp
    (show v.val ∈ closure (Core V : Set (Ambient V)) from v.property)
  let y : ℕ → zeroSpace V := fun n => ⟨x n,subset_closure (hx n)⟩
  have hy : Tendsto y atTop (𝓝 v) := tendsto_subtype_rng.mpr ht
  exact tendsto_nhds_unique ((b u).continuous.continuousAt.tendsto.comp hy)
    (show Tendsto (fun n => b u (y n)) atTop (𝓝 (0:ℝ)) by
      rw [show (fun n => b u (y n)) = fun _ => 0 from funext fun n => h (y n) (hx n)]
      exact tendsto_const_nhds)

theorem extend_weak {b : Form V} (he : ∀ u v, b u v = value C s u v.val)
    {u : Ambient V} {G : Scalar V}
    (hdiv : WeakDiv C (fun i => u (some i)) G)
    (hr : ∀ᵐ z ∂volume.restrict V, G z = -s * u none z) :
    b u = 0 := by
  apply on_core
  rintro v ⟨θ,hθ,ht,hd⟩
  have hl : (∫ z in V, θ z * G z) = -s * ⟪u none,v.val none⟫ := by
    rw [L2.inner_def,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ht,hr] with z hz hrz
    rw [hz,hrz,Real.inner_apply]
    ring
  have eq := hdiv θ hθ
  rw [he,value,sub_eq_zero]
  have hs : (∑ i : Idx, ∑ j : Idx, ∫ z in V,
      (v.val (some i) z * C z i j) * u (some j) z) =
      ∑ i : Idx, ∑ j : Idx, ∫ z in V,
        (realGrad θ z i * C z i j) * u (some j) z := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hd i] with z hz
    rw [hz]
  rw [hs]
  linarith

theorem shifted_inverse (ho : IsOpen V) (hb : ∀ x ∈ V, |first x| ≤ 1)
    (hc : SmoothCoeff V C) (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M)
    (hel : ∀ z ∈ V, ∀ v : Idx → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (hs : 4*|s| < a) :
    ∃ b : Form V, (∀ u v, b u v = value C s u v.val) ∧
      (b.comp (zeroSpace V).subtypeL).IsInvertible ∧
      ∃ R : (zeroSpace V →L[ℝ] ℝ) →L[ℝ] zeroSpace V,
        ∀ f, ‖R f‖ ≤ 5 / (a-4*|s|) * ‖f‖ ∧ ∀ x : zeroSpace V,
          x = R f ↔ ∀ y : zeroSpace V, value C s x.val y.val = f y := by
  obtain ⟨b,he⟩ := bounded_form ho C s hc hM
  let B := b.comp (zeroSpace V).subtypeL
  have hc' := coercive ho hb hc hM hel hs he
  have hi : B.IsInvertible := invertible hc'
  refine ⟨b,he,hi,B.inverse,?_⟩
  intro f
  constructor
  · let u := B.inverse f
    have e : B u = f := hi.self_apply_inverse f
    have hl := lower ho hc hM hel (fun i => u.val (some i))
    have hp := poincare ho hb u
    have hf := mul_le_mul_of_nonneg_left hp (abs_nonneg s)
    have hg := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hs.le)
    have hz := mul_le_mul_of_nonneg_right (le_abs_self s) (sq_nonneg ‖u.val none‖)
    have hx : b u.val u = f u := congrArg (fun g : zeroSpace V →L[ℝ] ℝ => g u) e
    rw [he,value,real_inner_self_eq_norm_sq] at hx
    have hlow : (a-4*|s|)*‖u‖^2 ≤ 5 * f u := by
      rw [norm_split]
      linarith only [hl,hf,hg,hz,hx]
    change ‖u‖ ≤ _
    rcases (norm_nonneg u).eq_or_lt with h|h
    · rw [← h]
      exact mul_nonneg (div_nonneg (by norm_num) (by linarith)) (norm_nonneg f)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < a-4*|s|)]
    apply le_of_mul_le_mul_right _ h
    have h1 : f u ≤ ‖f‖ * ‖u‖ := le_trans (le_abs_self _) (f.le_opNorm _)
    nlinarith only [hlow,h1]
  intro x
  rw [eq_comm,hi.inverse_apply_eq]
  constructor
  · intro hx y
    rw [← he,hx]
    rfl
  intro h
  apply ContinuousLinearMap.ext
  intro y
  rw [← h,← he]
  rfl

#print axioms extend_weak
#print axioms shifted_inverse

end PolarVolumes.LocalLift.Sobolev.Dirichlet
