import Results.SobolevMass
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix
variable {K s : Set Plane} (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (hs : IsOpen s)
  (hK : s ∩ sector T q₀ ⊆ K)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] E) (hw : Continuous W)
  (S M : Plane → Matrix (Fin 2) (Fin 2) ℝ)
  (he : ∀ u : tests, ∀ᵐ q ∂volume.restrict (s ∩ sector T q₀),
    RegularAt T q₀ S M u.val u.val q ∧ qPair M u.val u.val q = ‖W q (fderiv ℝ u.val q)‖^2)
  {a : ℝ} (ha : 0 < a)
  (hel : ∀ z ∈ domain T q₀ s, ∀ v : Idx → ℝ,
    a * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((block (L z) (S (y z)))⁻¹ *ᵥ v))

def gd (u : tests) (i : Idx) (z : Z) := realGrad (u.val ∘ liftPoint T q₀) z i

theorem gd_cont (u : tests) (i : Idx) : Continuous (gd T q₀ u i) :=
  (((tests_smooth u).comp (lift_smooth T q₀)).continuous_fderiv (by simp)).clm_apply
    continuous_const

def normL (v : Model.L K E) : Model.L K ℝ := (Lp.memLp v).norm.toLp _

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem normL_eq (v : Model.L K E) : ‖normL v‖ = ‖v‖ := by
  rw [normL,Lp.norm_toLp,eLpNorm_norm,Lp.norm_def]
  exact (Lp.memLp v).aestronglyMeasurable

include hs hK hk hw he ha hel in
theorem grad_bound (u : tests) (i : Idx) :
    ∀ᵐ z ∂volume.restrict (domain T q₀ s),
    ‖gd T q₀ u i z‖ ≤ (Real.sqrt a)⁻¹ * ‖pull T q₀ hs hK (normL (derivL W hk hw u)) z‖ := by
  let d := derivL W hk hw u
  have h1 : ⇑(normL d) =ᵐ[volume.restrict K] (fun q => ‖d q‖) := (Lp.memLp d).norm.coeFn_toLp
  have h2 : ⇑d =ᵐ[volume.restrict K] differential W u :=
    realize_ae hk (differential W) (smooth_differential W hw) u
  filter_upwards [pull_value T q₀ hs hK (normL d),pull_ae T q₀ hs hK h1,
    pull_ae T q₀ hs hK h2,liftPoint_ae T q₀ hs.measurableSet (he u),
    ae_restrict_of_ae diag_y_ne_ae,ae_restrict_mem (domain_open T q₀ hs).measurableSet]
    with z hz h3 h4 h5 hz' hin
  let v := realGrad (u.val ∘ liftPoint T q₀) z
  have hv : (v i)^2 ≤ v ⬝ᵥ v := by
    simp only [dotProduct,pow_two]
    exact Finset.single_le_sum (f:=fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h := (mul_le_mul_of_nonneg_left hv ha.le).trans (hel z hin v)
  have h6 := (qPair_point T q₀ S M u.val u.val z hz' h5.1).trans h5.2
  have hd : a * (v i)^2 ≤ ‖d (liftPoint T q₀ z)‖^2 := by
    rw [h4]
    exact h.trans_eq h6
  rw [hz,Function.comp_apply,h3,Real.norm_of_nonneg (norm_nonneg _),
    le_inv_mul_iff₀ (Real.sqrt_pos.2 ha)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt ha.le,Real.norm_eq_abs,sq_abs]
  exact hd

include hs hK hk hw he ha hel in
theorem grad_mem (u : tests) (i : Idx) :
    MemLp (gd T q₀ u i) 2 (volume.restrict (domain T q₀ s)) :=
  ((Lp.memLp _).norm.const_mul _).mono' (gd_cont T q₀ u i).aestronglyMeasurable
    (grad_bound T q₀ hs hK hk W hw S M he ha hel u i)

include hs hK hk hw he ha hel in
theorem grad_limit (u : ℕ → tests) (x : space hk W hw)
    (hu : Tendsto (fun n => test (A hk) (derivL W hk hw) (u n)) atTop (𝓝 x))
    (i : Idx) :
    ∃ (f : ℕ → Scalar (domain T q₀ s)) (g : Scalar (domain T q₀ s)),
      (∀ n, ⇑(f n) =ᵐ[volume.restrict (domain T q₀ s)] gd T q₀ (u n) i) ∧
      Tendsto f atTop (𝓝 g) := by
  let μ := volume.restrict (domain T q₀ s)
  let d := derivL W hk hw
  let P := pull T q₀ hs hK
  let f := fun n => (grad_mem T q₀ hs hK hk W hw S M he ha hel (u n) i).toLp _
  have hf (n) : ⇑(f n) =ᵐ[μ] gd T q₀ (u n) i :=
    (grad_mem T q₀ hs hK hk W hw S M he ha hel (u n) i).coeFn_toLp
  have h (m n : ℕ) : ‖f m - f n‖ ≤ (Real.sqrt a)⁻¹ * ‖P (normL (d (u m - u n)))‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (f m) (f n),hf m,hf n,
      grad_bound T q₀ hs hK hk W hw S M he ha hel (u m - u n) i] with z hz hm hn h'
    rw [hz,Pi.sub_apply,hm,hn]
    have heq : gd T q₀ (u m - u n) i z = gd T q₀ (u m) i z - gd T q₀ (u n) i z := by
      change fderiv ℝ (((u m).val ∘ liftPoint T q₀) - ((u n).val ∘ liftPoint T q₀)) z (axis i) = _
      rw [fderiv_sub (((tests_smooth (u m)).comp (lift_smooth T q₀)).differentiable (by simp) _)
        (((tests_smooth (u n)).comp (lift_smooth T q₀)).differentiable (by simp) _)]
      rfl
    rw [← heq]
    exact h'
  have hd := (derivative_limit hk W hw u x hu).cauchySeq
  let C := (Real.sqrt a)⁻¹ * ‖P‖
  have hc : 0 ≤ C := by unfold C; positivity
  have hf' : CauchySeq f := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hd (ε/(C+1)) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    have e := (lt_div_iff₀ (by positivity : 0 < C+1)).mp (hN n hn)
    rw [dist_eq_norm] at e ⊢
    refine (h n N).trans_lt ((mul_le_mul_of_nonneg_left (P.le_opNorm _)
      (by positivity : 0 ≤ (Real.sqrt a)⁻¹)).trans_lt ?_)
    rw [normL_eq,map_sub,← mul_assoc]
    change C * ‖d (u n) - d (u N)‖ < ε
    change ‖d (u n) - d (u N)‖ * (C+1) < ε at e
    linarith only [e,norm_nonneg (d (u n) - d (u N))]
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hf'
  exact ⟨f,g,hf,hg⟩

#print axioms grad_bound
#print axioms grad_mem
#print axioms grad_limit
end PolarVolumes.LocalLift.Sobolev