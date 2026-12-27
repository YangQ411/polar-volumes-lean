import Results.CTestPair
import Results.HomogeneousBridge
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore Transverse Input
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 7000
set_option synthInstance.maxHeartbeats 200000

variable {K s : Set Plane} (U : Barrier K) (T : Plane ≃ₗ[ℝ] Plane)
    (q₀ : Plane) (S : Plane → Mat₂) (hs : IsOpen s) (hK : s ∩ sector T q₀ ⊆ K)
    (hK' : K ∩ s ⊆ sector T q₀)
    (hN : ∀ q ∈ s ∩ sector T q₀, q ∈ interior K →
      dualMatrix U.g q = (linearPart T)ᵀ *
        ((Matrix.diagonal (corner T q₀ q))⁻¹ + S (corner T q₀ q)) * linearPart T)
    (hk : IsCompact K) (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)
    (hf : ∀ q ∈ interior K, ∀ α, ‖W q α‖^2 = cotNorm (fderiv ℝ U.g q) α)

lemma pair_limit {V : Set Z} (ho : IsOpen V) (hc : SmoothCoeff V (inverseBlock S))
    {θ : Z → ℝ} (hθ : Test V θ) {f : ℕ → Z → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    {g : Idx → Scalar V} {d : Idx → ℕ → Scalar V}
    (hd : ∀ i, Tendsto (d i) atTop (𝓝 (g i)))
    (hp : ∀ i n, ⇑(d i n) =ᵐ[volume.restrict V] fun z => realGrad (f n) z i) :
    Tendsto (fun n => ∫ z in V, liftedPair S θ (f n) z) atTop
      (𝓝 (∑ i, ∑ j, ∫ z in V, (realGrad θ z i * inverseBlock S z i j) * g j z)) := by
  let p := fun (n : ℕ) (i j : Idx) (z : Z) =>
    (realGrad θ z i * inverseBlock S z i j) * realGrad (f n) z j
  have hi (n : ℕ) (i j : Idx) : IntegrableOn (p n i j) V := by
    simp only [p,mul_assoc]
    apply Integrable.integrableOn
    apply (hθ.partial i).mul_integrable
    intro z hz
    exact ((hc z hz i j).continuousAt.mul
      (((hf n).contDiffAt.fderiv_right (m:=1) (by simp)).clm_apply
        (contDiffAt_const (c:=axis j))).continuousAt).continuousWithinAt
  have hh : Tendsto (fun n => ∑ i, ∑ j, ∫ z in V, p n i j z) atTop
      (𝓝 (∑ i, ∑ j, ∫ z in V, (realGrad θ z i * inverseBlock S z i j) * g j z)) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have h : ContinuousOn (fun z => inverseBlock S z i j) V :=
      fun z hz => (hc z hz i j).continuousAt.continuousWithinAt
    exact integral_limit (hd j) (hp j) ((hθ.partial i).mem h ho)
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  have he (z : Z) : liftedPair S θ (f n) z = ∑ i, ∑ j, p n i j z := by
    simp only [liftedPair, Matrix.mulVec, dotProduct, Finset.mul_sum, p, inverseBlock, mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi n i j))]
  exact Finset.sum_congr rfl (fun i _ => (integral_finsetSum _ (fun j _ => hi n i j)).symm)

variable {a : ℝ} (ha : 0 < a)
  (hel : ∀ z ∈ domain T q₀ s, ∀ v : Idx → ℝ,
    a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (inverseBlock S z *ᵥ v))
  (hc : SmoothCoeff (domain T q₀ s) (inverseBlock S))

include hK' hN hf ha hel hc in
theorem supported_lift {x : space hk W hw} {G : Model.L K ℝ} (hx : WeakGraph hk W hw x G) :
    ∃ (u : ℕ → tests) (g : Idx → Scalar (domain T q₀ s)),
      Dirichlet.ApproxJet (domain T q₀ s) (fun n => (u n).val ∘ liftPoint T q₀)
        (⇑(pull T q₀ hs hK (J hk W hw x))) (fun i => ⇑(g i)) ∧
      WeakFirst (pull T q₀ hs hK (J hk W hw x)) g ∧
      ∀ (θ : tests), tsupport θ.val ⊆ s → Test (domain T q₀ s) (θ.val ∘ liftPoint T q₀) →
        (∫ z in domain T q₀ s, θ.val (liftPoint T q₀ z) * pull T q₀ hs hK G z) =
        -∑ i, ∑ j, ∫ z in domain T q₀ s,
          (realGrad (θ.val ∘ liftPoint T q₀) z i * inverseBlock S z i j) * g j z := by
  obtain ⟨f,hf',ht⟩ := mem_closure_iff_seq_limit.mp (dense (A hk) (derivL W hk hw) x)
  choose u hu using hf'
  have h : Tendsto (fun n => test (A hk) (derivL W hk hw) (u n)) atTop (𝓝 x) :=
    ht.congr' (Eventually.of_forall fun n => (hu n).symm)
  have he := energy_bridge U T q₀ S hs hK hN W hf
  choose d g hg using grad_limit T q₀ hs hK hk W hw S (dualMatrix U.g) he ha hel u x h
  have hm : Tendsto (fun n => pull T q₀ hs hK (A hk (u n))) atTop
      (𝓝 (pull T q₀ hs hK (J hk W hw x))) :=
    ((pull T q₀ hs hK).continuous.tendsto _).comp (((J hk W hw).continuous.tendsto _).comp h)
  have hs' (n : ℕ) : ContDiff ℝ ∞ ((u n).val ∘ liftPoint T q₀) :=
    (tests_smooth (u n)).comp (lift_smooth T q₀)
  have hm' := fun n => pull_test T q₀ hs hK hk (u n)
  have hgd (i) := (hg i).2
  have hgr (i) := (hg i).1
  refine ⟨u,g,⟨hs',Lp.stronglyMeasurable _,fun i => Lp.stronglyMeasurable (g i),
    ⟨_,_,hm',EventuallyEq.rfl,hm⟩,fun i => ⟨d i,g i,hgr i,EventuallyEq.rfl,hgd i⟩⟩,
    weak_first (domain_open T q₀ hs) hs' hm hm' hgd hgr,?_⟩
  intro θ ht' hθ
  rw [supported_mass T q₀ hs hK hK' hk G θ ht',← hx θ,mixed_snd,mul_neg]
  apply congrArg Neg.neg
  have htend : Tendsto (fun n => areaFactor T * ⟪derivL W hk hw (u n),derivL W hk hw θ⟫)
      atTop (𝓝 (areaFactor T * ⟪x.val.snd,derivL W hk hw θ⟫)) :=
    tendsto_const_nhds.mul ((derivative_limit hk W hw u x h).inner tendsto_const_nhds)
  refine tendsto_nhds_unique htend ?_
  apply (pair_limit S (domain_open T q₀ hs) hc hθ hs' hgd hgr).congr'
  exact Eventually.of_forall fun n =>
    supported_pair U T q₀ S hs hK hK' hN hk W hw hf θ (u n) ht'

#print axioms pair_limit
#print axioms supported_lift
end PolarVolumes.LocalLift.Sobolev
