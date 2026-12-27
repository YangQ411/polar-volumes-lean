import Results.EFluxGradient
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

lemma positive_ray {p w : Plane → Plane} {g : ℝ → Plane → ℝ}
    (hp : Differentiable ℝ p) (hw : Differentiable ℝ w)
    (ha : ∀ x d, d ≠ 0 → 0 < dot (fderiv ℝ p x d) d)
    (hg : ∀ t x, HasFDerivAt (g t) (cot (p x + t • w x)) x)
    (hj : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, 0 < jacobian (fun y => p y + t • w y) x)
    (x d : Plane) (hd : d ≠ 0) :
    0 < dot (fderiv ℝ (fun y => p y + w y) x d) d := by
  let a := fun t : ℝ => dot (fderiv ℝ (fun y => p y + t • w y) x d) d
  have he (t : ℝ) : fderiv ℝ (fun y => p y + t • w y) x = fderiv ℝ p x + t • fderiv ℝ w x :=
    ((hp x).hasFDerivAt.add ((hw x).hasFDerivAt.const_smul t)).fderiv
  have hc : Continuous a := by
    simp only [a,he,dot]
    fun_prop
  have h0 : 0 < a 0 := by simpa [a] using ha x d hd
  suffices 0 < a 1 by simpa [a] using this
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) (left_mem_Icc.mpr zero_le_one)
    hc.continuousOn (show (0:ℝ) ∈ Icc (a 1) (a 0) from ⟨h,h0.le⟩)
  have hs : ∀ᶠ y in 𝓝 x, HasFDerivAt (g t) ((cotL ∘ (fun z => p z + t • w z)) y) y :=
    Eventually.of_forall (hg t)
  exact elliptic_ne _ (hj t ht x) (second_derivative_symmetric_of_eventually_of_real hs
    (cotL.hasFDerivAt.comp x ((hp x).add ((hw x).const_smul t)).hasFDerivAt)) d hd ht'

theorem primal_ray {K : Set Plane} {f : Plane → ℝ} {p : Plane → Plane}
    (P : Primal K f p) (w : Plane → Plane) (v : Plane → ℝ) (hw : Differentiable ℝ w)
    (hg : ∀ t : ℝ, ∀ x, HasFDerivAt (fun y => f y + t * v y) (cot (p x + t • w x)) x)
    (hj : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, 0 < jacobian (fun y => p y + t • w y) x)
    (M : ℝ) (hm : ∀ x, ‖v x‖ ≤ M) :
    Primal K (fun y => f y + v y) (fun y => p y + w y) := by
  refine ⟨fun x => by simpa using hg 1 x,P.jac.add hw,
    positive_ray (g:=fun t y => f y + t * v y) P.jac hw P.positive hg hj,⟨?_,?_⟩⟩
  · obtain ⟨C,hC⟩ := P.growth.lower
    exact ⟨C+M,fun x y hy => by linarith [hC x y hy,(abs_le.mp (hm x)).1]⟩
  · obtain ⟨C,hC⟩ := P.growth.upper
    refine ⟨C+M,fun x => ?_⟩
    obtain ⟨y,hy,he⟩ := hC x
    exact ⟨y,hy,by linarith [(abs_le.mp (hm x)).2]⟩

#print axioms primal_ray
end PolarVolumes.LocalLift
