import Results.EPrimalMove
import Results.EBanachLog
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)


def fluxLog (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α)) (u : A.TwoSpace α) :=
  logOne (L u + Q u u)

def GeometricPolynomial (v : ι → Vec) (F : Fan ι) (z : Plane) (k : Plane → Plane)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α)) : Prop :=
  ∀ (u : A.TwoSpace α) q, q ∈ interior (body v z) →
    descend (L u) q = (entries (fderiv ℝ (displacement v F z k u) q)).trace ∧
    descend (Q u u) q = (entries (fderiv ℝ (displacement v F z k u) q)).det

include hv dk hd H ha in
theorem near_jacobian (U : Barrier (body v z))
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (he : GeometricPolynomial v F z k L Q) :
    ∀ᶠ u in 𝓝 (0 : A.TwoSpace α),
      (∀ q ∈ body v z, 0 < 1 + descend (L u + Q u u) q) ∧
      ∀ x, let p := move (displacement v F z k u) ∘ U.q
           0 < jacobian p x ∧
           descend (fluxLog L Q u) (U.q x) = Real.log (jacobian p x / jacobian U.q x) := by
  filter_upwards [OpenPath.smooth_log L Q] with u hu
  have hs (q) (hq : q ∈ body v z) :
      0 < 1 + descend (L u + Q u u) q ∧
      descend (fluxLog L Q u) q = Real.log (1 + descend (L u + Q u u) q) := by
    obtain ⟨w,rfl⟩ := show q ∈ range A.point from by rw [H.2]; exact hq
    rw [descend_site,descend_site]
    exact hu.2 w
  refine ⟨fun q hq => (hs q hq).1,?_⟩
  intro x p
  have hj : jacobian p x = (1 + descend (L u + Q u u) (U.q x)) * jacobian U.q x := by
    rw [descend_add,(he u _ (U.mem x)).1,(he u _ (U.mem x)).2]
    rw [← add_assoc]
    exact move_jacobian U.q _ x (U.differentiable_q x) (jet_flux_diff hv dk hd H ha u (U.mem x))
  obtain ⟨hp,hs'⟩ := hs _ (interior_subset (U.mem x))
  have hq := U.primal.det_pos x
  rw [hj,mul_div_cancel_right₀ _ hq.ne']
  exact ⟨mul_pos hp hq,hs'⟩

#print axioms near_jacobian
end PolarVolumes.LocalLift
