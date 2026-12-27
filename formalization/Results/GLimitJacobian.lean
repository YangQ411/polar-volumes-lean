import Results.FLimitGradient
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


/-- The primal log ratio converges directly from the scalar path equation.
The reference determinant is fixed and strictly positive. -/
theorem second_jacobian_limit {K : Set Plane} {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (B : Primal K φ₀ p₀)
    {t c : ℕ → ℝ} {t₀ c₀ : ℝ}
    {f : ℕ → Plane → ℝ} {p : ℕ → Plane → Plane} {u : Plane → ℝ} {q : Plane → Plane}
    (ht : Tendsto t atTop (𝓝 t₀)) (hc : Tendsto c atTop (𝓝 c₀))
    (hu : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (u x)))
    (h : ∀ n, Primal K (f n) (p n) ∧ Equation (f n) φ₀ (p n) p₀ (t n) (c n))
    (P : Primal K u q) (he : Equation u φ₀ q p₀ t₀ c₀) (x : Plane) :
    Tendsto (fun n => jacobian (p n) x) atTop (𝓝 (jacobian q x)) ∧
    Tendsto (fun n => Real.log (jacobian (p n) x / jacobian p₀ x)) atTop
      (𝓝 (Real.log (jacobian q x / jacobian p₀ x))) := by
  have hlog : Tendsto (fun n => Real.log (jacobian (p n) x / jacobian p₀ x)) atTop
      (𝓝 (Real.log (jacobian q x / jacobian p₀ x))) := by
    rw [he x]
    exact ((tendsto_const_nhds.sub ((tendsto_const_nhds.mul ht).mul
      ((hu x).sub tendsto_const_nhds))).add hc).congr'
      (Eventually.of_forall fun n => ((h n).2 x).symm)
  refine ⟨?_,hlog⟩
  have hp (n) := (h n).1.det_pos x
  have h₀ := B.det_pos x
  have hj := hlog.rexp.mul (tendsto_const_nhds (x:=jacobian p₀ x))
  have hx (n) := Real.exp_log (div_pos (hp n) h₀)
  simpa only [hx,Real.exp_log (div_pos (P.det_pos x) h₀),
    div_mul_cancel₀ _ h₀.ne'] using hj

#print axioms second_jacobian_limit
end PolarVolumes.LocalLift
