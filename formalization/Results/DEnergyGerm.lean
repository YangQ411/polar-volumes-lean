import Results.CTestPair
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore Transverse Input
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 260000

variable {K : Set Plane} (hk : IsCompact K)
  (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W)

lemma test_germ {u v : tests} (he : ∀ q ∈ K, u.val =ᶠ[𝓝 q] v.val) :
    A hk u = A hk v ∧ derivL W hk hw u = derivL W hk hw v := by
  constructor
  · apply Lp.ext
    refine (realize_ae hk tests.subtype (fun a => (tests_smooth a).continuous) u).trans
      (EventuallyEq.trans ?_ (realize_ae hk tests.subtype (fun a => (tests_smooth a).continuous) v).symm)
    filter_upwards [ae_restrict_mem hk.measurableSet] with q hq using (he q hq).eq_of_nhds
  apply Lp.ext
  refine (realize_ae hk (differential W) (smooth_differential W hw) u).trans
    (EventuallyEq.trans ?_ (realize_ae hk (differential W) (smooth_differential W hw) v).symm)
  filter_upwards [ae_restrict_mem hk.measurableSet] with q hq
  exact congrArg (W q) ((he q hq).fderiv_eq (𝕜:=ℝ))

theorem sum_pair {x : space hk W hw} {G : Model.L K ℝ}
    (θ : tests) {M : Type} [Fintype M] (p : M → tests)
    (h : ∀ j, ⟪G,A hk (p j)⟫ = -⟪x.val.snd,derivL W hk hw (p j)⟫)
    (he : ∀ q ∈ K, θ.val =ᶠ[𝓝 q] (fun y => ∑ j, (p j).val y)) :
    -energy (J hk W hw) x (test (A hk) (derivL W hk hw) θ) = ⟪G,A hk θ⟫ := by
  have he' (q) (hq : q ∈ K) : θ.val =ᶠ[𝓝 q] (∑ j, p j : tests).val := by
    filter_upwards [he q hq] with y hy
    rw [Submodule.coe_sum,Finset.sum_apply]
    exact hy
  obtain ⟨hm,hd⟩ := test_germ hk W hw he'
  rw [mixed_snd]
  change -⟪x.val.snd,derivL W hk hw θ⟫ = _
  rw [hm,hd,map_sum,map_sum,inner_sum,inner_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (h j).symm

#print axioms test_germ
#print axioms sum_pair
end PolarVolumes.LocalLift.Sobolev
