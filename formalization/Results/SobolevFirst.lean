import Results.SobolevMass
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {θ f : Z → ℝ}
structure Test (V : Set Z) (θ : Z → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ θ
  compact : HasCompactSupport θ
  inside : tsupport θ ⊆ V

theorem Test.partial (h : Test V θ) (i : Idx) :
    Test V (fun z => realGrad θ z i) where
  smooth := (h.smooth.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  compact := (h.compact.fderiv ℝ).comp_left (g:=fun L : Z →L[ℝ] ℝ => L (axis i)) rfl
  inside := (tsupport_comp_subset (g:=fun L : Z →L[ℝ] ℝ => L (axis i)) rfl
    (fderiv ℝ θ)).trans ((tsupport_fderiv_subset ℝ).trans h.inside)

lemma Test.zero (h : Test V θ) (x : Z) (hx : x ∉ V) : θ x = 0 := by
  by_contra hn
  exact hx (h.inside (subset_tsupport θ hn))

lemma Test.mul_integrable (h : Test V θ) (hf : ContinuousOn f V) :
    Integrable (fun z => θ z * f z) := by
  have hm : ContinuousOn (fun z => θ z * f z) (tsupport θ) :=
    h.smooth.continuous.continuousOn.mul (hf.mono h.inside)
  refine (hm.integrableOn_compact h.compact).integrable_of_forall_notMem_eq_zero ?_
  intro z hz
  have he : θ z = 0 := by
    by_contra hn
    exact hz (subset_tsupport θ hn)
  rw [he,zero_mul]

lemma Test.mem (h : Test V θ) {a : Z → ℝ} (ha : ContinuousOn a V) (ho : IsOpen V) :
    MemLp (fun z => θ z * a z) 2 (volume.restrict V) := by
  have hc := (h.smooth.continuous.continuousOn (s:=V)).mul ha
  apply (memLp_two_iff_integrable_sq (hc.aestronglyMeasurable ho.measurableSet)).mpr
  have hh := h.mul_integrable ((h.smooth.continuous.continuousOn.mul ha).mul ha)
  apply Integrable.mono_measure _ Measure.restrict_le_self
  simpa only [Pi.mul_apply,pow_two,mul_assoc,mul_left_comm,mul_comm] using hh

lemma Test.memLp (h : Test V θ) : MemLp θ 2 (volume.restrict V) := by
  refine (memLp_two_iff_integrable_sq h.smooth.continuous.aestronglyMeasurable).mpr ?_
  simpa only [pow_two] using (h.mul_integrable h.smooth.continuous.continuousOn).restrict (s:=V)

lemma Test.ibp (h : Test V θ) (_ho : IsOpen V)
    (hf : ∀ z ∈ V, ContDiffAt ℝ ∞ f z) (i : Idx) :
    (∫ z in V, θ z * realGrad f z i) = -∫ z in V, realGrad θ z i * f z := by
  have hc : ContinuousOn f V := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun z => realGrad f z i) V := fun z hz =>
    (((hf z hz).fderiv_right (m:=1) (by simp)).clm_apply
      (contDiffAt_const (c:=axis i))).continuousAt.continuousWithinAt
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [h.zero z hz,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [(h.partial i).zero z hz,zero_mul])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f:=θ) (g:=f) (v:=axis i)
    ((h.partial i).mul_integrable hc) (h.mul_integrable hd) (h.mul_integrable hc)
    (fun x _ => h.smooth.differentiable (by simp) x)
    (fun x hx => (hf x (h.inside hx)).differentiableAt (by simp))

lemma integral_limit {u : ℕ → Scalar V} {U : Scalar V} (hu : Tendsto u atTop (𝓝 U))
    {g : ℕ → Z → ℝ} (hg : ∀ n, ⇑(u n) =ᵐ[volume.restrict V] g n)
    (ha : MemLp θ 2 (volume.restrict V)) :
    Tendsto (fun n => ∫ z in V, θ z * g n z) atTop (𝓝 (∫ z in V, θ z * U z)) := by
  have he (v : Scalar V) (w : Z → ℝ) (hv : ⇑v =ᵐ[volume.restrict V] w) :
      ⟪ha.toLp θ,v⟫ = ∫ z in V, θ z * w z := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp,hv] with z hz hvz
    rw [hz,hvz,Real.inner_apply]
  rw [← he U _ EventuallyEq.rfl]
  exact (tendsto_const_nhds.inner hu).congr' (Eventually.of_forall fun n => he _ _ (hg n))

def WeakFirst (v : Scalar V) (g : Idx → Scalar V) : Prop :=
  ∀ θ, Test V θ → ∀ i, (∫ z in V, θ z * g i z) = -∫ z in V, realGrad θ z i * v z

lemma weak_first {v : Scalar V} {g : Idx → Scalar V} {u : ℕ → Z → ℝ}
    (ho : IsOpen V) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    {f : ℕ → Scalar V} (hf : Tendsto f atTop (𝓝 v))
    (he : ∀ n, ⇑(f n) =ᵐ[volume.restrict V] u n)
    {d : Idx → ℕ → Scalar V} (hd : ∀ i, Tendsto (d i) atTop (𝓝 (g i)))
    (hp : ∀ i n, ⇑(d i n) =ᵐ[volume.restrict V] fun z => realGrad (u n) z i) :
    WeakFirst v g := by
  intro θ hθ i
  apply tendsto_nhds_unique (integral_limit (hd i) (hp i) hθ.memLp)
  refine (integral_limit hf he (hθ.partial i).memLp).neg.congr' ?_
  exact Eventually.of_forall fun n => (hθ.ibp ho (f:=u n) (fun _ _ => (hu n).contDiffAt) i).symm

#print axioms Test.ibp
#print axioms integral_limit
#print axioms weak_first
end PolarVolumes.LocalLift.Sobolev