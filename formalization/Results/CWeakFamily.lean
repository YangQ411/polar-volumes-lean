import Results.CWeakRadial
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Rotation
open Area MeasureTheory Set Filter Metric TopologicalSpace Dirichlet
open scoped Topology ContDiff Matrix
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 8000

variable {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {s : Set Plane} {θ : Z → ℝ}

def loc (δ : ℝ) (z : Z) := ((δ,δ) : Axis.XY) + axes z
def family (c : Z → ℝ) (f : Axis.XY → ℝ) (δ : ℝ) (z : Z) := c z * Axis.down f (loc δ z)

variable {f : Axis.XY → ℝ} {c : Z → ℝ}

lemma loc_cont : Continuous (fun p : ℝ × Z => loc p.1 p.2) :=
  (continuous_fst.prodMk continuous_fst).add (axes_smooth.continuous.comp continuous_snd)

lemma family_cont (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) :
    Continuous (Function.uncurry (family c f)) :=
  (hc.continuous.comp continuous_snd).mul ((Axis.down_cont hf).comp loc_cont)

lemma loc_deriv (hf : ContDiff ℝ ∞ f) (hp : Axis.parity f)
    {δ : ℝ} (hd : 0 ≤ δ) (z : Z) :
    HasFDerivAt (Axis.down f ∘ loc δ)
      ((Axis.gradient f (loc δ z)).comp (fderiv ℝ axes z)) z := by
  have he : HasFDerivAt (loc δ) (fderiv ℝ axes z) z :=
    ((axes_smooth.differentiable (by simp) z).hasFDerivAt).const_add ((δ,δ):Axis.XY)
  apply (Axis.down_derivative hf hp _).comp_hasFDerivAt z he
  exact Eventually.of_forall fun x =>
    ⟨add_nonneg hd (axes_closed x).1, add_nonneg hd (axes_closed x).2⟩

lemma family_grad (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) (hp : Axis.parity f)
    (i : Idx) (K : Set Z) :
    ContinuousOn (fun w : ℝ × Z => realGrad (family c f w.1) w.2 i)
      ((Icc (0:ℝ) 1) ×ˢ K) := by
  have hg : Continuous (Axis.gradient f) :=
    ((Axis.down_cont (Axis.sx_smooth hf)).smul continuous_const).add
      ((Axis.down_cont (Axis.sy_smooth hf)).smul continuous_const)
  have h : Continuous (fun p : ℝ × Z =>
      c p.2 * Axis.gradient f (loc p.1 p.2) (fderiv ℝ axes p.2 (axis i)) +
      Axis.down f (loc p.1 p.2) * fderiv ℝ c p.2 (axis i)) :=
    ((hc.continuous.comp continuous_snd).mul
      ((hg.comp loc_cont).clm_apply
        (((axes_smooth.continuous_fderiv (by simp)).comp continuous_snd).clm_apply
          continuous_const))).add
    (((Axis.down_cont hf).comp loc_cont).mul
      (((hc.continuous_fderiv (by simp)).comp continuous_snd).clm_apply continuous_const))
  refine h.continuousOn.congr ?_
  intro p hp'
  change fderiv ℝ (fun z => c z * (Axis.down f ∘ loc p.1) z) p.2 (axis i) = _
  have he := loc_deriv hf hp hp'.1.1 p.2
  rw [fderiv_fun_mul (hc.differentiable (by simp) _) he.differentiableAt,he.fderiv]
  simp [add_comm]

#print axioms family_grad
end PolarVolumes.LocalLift.Sobolev.Rotation