import Results.ERebuildMain
import Results.ERebuildMove
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


/-- Positive Hessian determinant excludes degeneracy in two dimensions.
Support growth selects the positive branch without smallness. -/
theorem convex_from_growth {K : Set Plane} {u : Plane → ℝ} {g : Plane → Plane}
    (hi : (0:Plane) ∈ interior K) (hG : Growth K u)
    (hg : ∀ y, HasFDerivAt u (cot (g y)) y)
    (hr : ContDiff ℝ ∞ g)
    (hp : ∀ y, 0 < jacobian g y) :
    Primal K u g := by
  refine ⟨hg,hr.differentiable (by simp),?_,hG⟩
  intro x d hd
  let A := fun y => dot (fderiv ℝ g y d) d
  have hn (y) : A y ≠ 0 := by
    refine elliptic_ne _ (hp y) ?_ d hd
    have h : ∀ᶠ z in 𝓝 y, HasFDerivAt u ((cotL ∘ g) z) z := Eventually.of_forall hg
    exact second_derivative_symmetric_of_eventually_of_real h
      (cotL.hasFDerivAt.comp y (hr.differentiable (by simp) y).hasFDerivAt)
  have ha : Continuous A := by
    have c : Continuous (fderiv ℝ g) := hr.continuous_fderiv (by simp)
    exact (continuous_const (y := cotL)).clm_apply (c.clm_apply (continuous_const (y := d)))
      |>.clm_apply (continuous_const (y := d))
  have hc : Continuous u := continuous_iff_continuousAt.mpr (fun y => (hg y).continuousAt)
  obtain ⟨y,hm⟩ := tilt_attains hG hc hi
  by_contra! h
  have neg (w) : A w < 0 := by
    by_contra! hw
    obtain ⟨a,_,he⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ w)
      ha.continuousOn (show (0:ℝ) ∈ Icc (A x) (A w) from ⟨h,hw⟩)
    exact hn a he
  let l := fun t : ℝ => y + t • d
  let F := fun t => u (l t)
  let G := fun t => dot (g (l t)) d
  have dl (t : ℝ) : HasDerivAt l d t := by
    simpa only [one_smul,l] using ((hasDerivAt_id' t).smul_const d).const_add y
  have df (t) : HasDerivAt F (G t) t := (hg _).comp_hasDerivAt t (dl t)
  have m (t) : F 0 ≤ F t := by simpa [F,l,tilt,dot] using hm (l t)
  have hf : IsLocalMin F 0 := Eventually.of_forall m
  have z := hf.hasDerivAt_eq_zero (df 0)
  have dg (t) : HasDerivAt G (A (l t)) t := by
    have h' := (hr.differentiable (by simp) (l t)).hasFDerivAt.comp_hasDerivAt t (dl t)
    simpa [G,A,Function.comp_def,cot_apply,dot,mul_comm] using
      (cot d).hasFDerivAt.comp_hasDerivAt t h'
  have hG' : StrictAnti G := strictAnti_of_deriv_neg (fun t => by rw [(dg t).deriv]; exact neg _)
  have mf := strictAntiOn_of_deriv_neg (convex_Icc (0:ℝ) 1)
    (show ContinuousOn F (Icc 0 1) from fun t _ => (df t).continuousAt.continuousWithinAt)
    (by
      intro t ht
      rw [(df t).deriv,← z]
      rw [interior_Icc] at ht
      exact hG' ht.1)
  exact (mf (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one).not_ge (m 1)

#print axioms convex_from_growth
end PolarVolumes.LocalLift
