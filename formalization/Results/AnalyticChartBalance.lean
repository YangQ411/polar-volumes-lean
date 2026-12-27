import Results.AnalyticChart
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
namespace PolarVolumes.Analytic.Balance
open Reduction Reduction.Patch Reduction.Patch.Balance
open PentagonToric (Vec)
open scoped ContDiff Topology Classical
variable {ι : Type} [Fintype ι] {v : ι → Vec}

/-- Real logarithmic rescalings preserving the toric characters. -/
def K (v : ι → Vec) : Submodule ℝ (ι → ℝ) where
  carrier := kernel v
  zero_mem' := kernel_zero
  add_mem' := by
    intro a b ha hb
    simpa using kernel_line ha hb 1
  smul_mem' := by
    intro t a ha
    simpa using kernel_line kernel_zero ha t

def pairing (v : ι → Vec) : (ι → ℝ) →L[ℝ] (K v →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun a : ι → ℝ => LinearMap.toContinuousLinearMap {
      toFun := fun d : K v => ∑ k, a k * d.val k
      map_add' := by intros; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c d
        simp [Finset.mul_sum, mul_left_comm] }
    map_add' := by
      intro a b
      ext d
      simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro c a
      ext d
      simp [Finset.mul_sum,mul_assoc] }

theorem pairing_apply (x : ι → ℝ) (d : K v) :
    pairing v x d = ∑ k, x k * d.val k := by
  rfl

theorem scaled_smooth (v : ι → Vec) :
    ContDiff ℝ ∞ (fun z : (ι → ℂ) × K v => scaled z.1 z.2.val) := by
  apply contDiff_pi.mpr
  intro i
  have h : ContDiff ℝ ∞ (fun z : (ι → ℂ) × K v => Real.exp (z.2.val i)) :=
    (((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff.comp
      ((K v).subtypeL.contDiff.comp contDiff_snd))).exp
  exact (Complex.ofRealCLM.contDiff.comp h).mul
    (show ContDiff ℝ ∞ (fun z : (ι → ℂ) × K v => z.1 i) by fun_prop)

def residual (v : ι → Vec) (z : (ι → ℂ) × K v) : K v →L[ℝ] ℝ :=
  pairing v (squared (scaled z.1 z.2.val))

private theorem smooth_aux {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) :
    ContDiff ℝ ∞ (fun r : E => f r) := f.contDiff

set_option maxHeartbeats 400000 in
theorem residual_smooth (v : ι → Vec) : ContDiff ℝ ∞ (residual v) := by
  have hp : ContDiff ℝ ∞ (fun r : ι → ℝ => pairing v r) :=
    smooth_aux (E := ι → ℝ) (F := K v →L[ℝ] ℝ) (pairing v)
  exact hp.comp ((squared_smooth.of_le le_top).comp (scaled_smooth v))

def jac (x : ι → ℂ) (d : K v) : K v →L[ℝ] (K v →L[ℝ] ℝ) :=
  (fderiv ℝ (residual v) (x,d)).comp (ContinuousLinearMap.inr ℝ _ _)

theorem derivative (x : ι → ℂ) (d e : K v) :
    jac x d e e = ∑ i, 2 * squared (scaled x d.val) i * (e.val i)^2 := by
  have h : HasDerivAt (fun t : ℝ => (x,d+t • e)) (0,e) 0 := by
    apply (hasDerivAt_const _ _).prodMk
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add d)
  have hd := (residual_smooth v).differentiable (by simp) (x,d)
  have h' : HasDerivAt (fun t : ℝ => residual v (x,d+t • e)) (jac x d e) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  have he : HasDerivAt (fun t : ℝ => residual v (x,d+t • e) e) (jac x d e e) 0 := by
    simpa using h'.clm_apply (hasDerivAt_const 0 e)
  apply he.unique
  simp only [residual,pairing_apply,scaled_sq,Submodule.coe_add,Submodule.coe_smul_of_tower,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine HasDerivAt.fun_sum (A := fun i (t : ℝ) =>
    squared x i * Real.exp (2 * (d.val i + t * e.val i)) * e.val i) ?_
  intro i _
  have h₀ := (((hasDerivAt_id' (0:ℝ)).mul_const (e.val i)).const_add (d.val i)).const_mul 2
  convert (h₀.exp.const_mul (squared x i)).mul_const (e.val i) using 1
  rw [zero_mul,add_zero]
  ring


private theorem dual_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →L[ℝ] E →L[ℝ] ℝ) (hk : f.toLinearMap.ker = ⊥) : f.IsInvertible := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    simp
  have inj : Function.Injective f.toLinearMap := LinearMap.ker_eq_bot.mp hk
  have sur : Function.Surjective f.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hd).mp inj
  exact ⟨(LinearEquiv.ofBijective f.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩

variable (p : Reduction.Patch v)
include p

theorem supported_zero (e : K v) (h : ∀ k, k ≠ p.i → k ≠ p.j → e.val k = 0) : e = 0 := by
  apply Subtype.ext
  funext k
  let r := p.lift (δ k p.i) (δ k p.j) 0
  have he : ∑ l, (δ k l-r l)*e.val l = e.val k := by
    have hk : e.val ∈ kernel v := e.property
    simp only [sub_mul,Finset.sum_sub_distrib,hk r (p.lift_row _ _ _),sub_zero]
    simpa only [mul_comm] using (testδ e.val k)
  rw [← he]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hi : l = p.i
  · rw [hi,show r p.i = _ from (p.lift_coords _ _ 0).1,sub_self,zero_mul]
  by_cases hj : l = p.j
  · rw [hj,show r p.j = _ from (p.lift_coords _ _ 0).2.1,sub_self,zero_mul]
  rw [h l hi hj,mul_zero]

set_option maxHeartbeats 400000 in
theorem jac_inv (x : ι → ℂ) (hx : ∀ k, k ≠ p.i → k ≠ p.j → x k ≠ 0) (d : K v) :
    (jac x d).IsInvertible := by
  have hk : (jac x d).toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr ?_
    intro e he
    have hz := derivative x d e
    change jac x d e = 0 at he
    rw [he,zero_apply] at hz
    apply supported_zero p e
    intro k hi hj
    have hm := (Finset.sum_eq_zero_iff_of_nonneg (f := fun i =>
      2 * squared (scaled x d.val) i * (e.val i)^2) fun i _ =>
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)).mp hz.symm k
          (Finset.mem_univ k)
    have hp : 0 < squared (scaled x d.val) k := by
      rw [scaled_sq]
      exact mul_pos (pow_pos (norm_pos_iff.mpr (hx k hi hj)) 2) (Real.exp_pos _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hm).resolve_left (mul_pos (by norm_num) hp).ne')
  exact dual_inv (jac x d) hk

set_option maxHeartbeats 400000 in
theorem local_balance (hc : ∀ k, k ≠ p.i → k ≠ p.j → 0 < p.C k)
    (x : ι → ℂ) (hx : ∀ k, k ≠ p.i → k ≠ p.j → x k ≠ 0) :
    ∃ D : (ι → ℂ) → K v, ContDiffAt ℝ ∞ D x ∧
      ∀ᶠ y in 𝓝 x, squared (scaled y (D y).val) ∈ rowSpace v := by
  obtain ⟨b,hb,hm⟩ := minimum p hc x hx
  let d : K v := ⟨b,hb⟩
  have hz : residual v (x,d) = 0 := by
    ext e
    exact vanishing hb hm _ e.property
  have hs := (residual_smooth v).contDiffAt (x := (x,d))
  have hi := jac_inv p x hx d
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hs.implicitFunction hn hi, hs.contDiffAt_implicitFunction hn hi,?_⟩
  filter_upwards [hs.eventually_apply_implicitFunction hn hi] with y hy
  rw [hz] at hy
  apply row_of_kernel p
  intro e he
  exact DFunLike.congr_fun hy (⟨e,he⟩ : K v)

end PolarVolumes.Analytic.Balance
