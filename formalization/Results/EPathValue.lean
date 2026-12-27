import Results.EPathStage
import Results.EPathResidual
import Results.EPrimalMove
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

open Continuation
include H in
theorem residual_value (D : A.TwoSpace α → A.ZeroSpace α)
    (n : A.TwoSpace α →L[ℝ] ℝ) (a g : A.ZeroSpace α)
    (h1 : ∀ w, a.val.val.1 w = 1) (r s ε : ℝ) (u : A.TwoSpace α) (d : ℝ)
    {q : Plane} (hq : q ∈ body v z) :
    descend (pathResidual D (A.inclusion α) n a g r s (ε,u,d)).1 q =
    descend (D u) q + (r + s*ε) * jetValue u q + ε * descend g q - d := by
  rw [← H.2] at hq
  obtain ⟨w,rfl⟩ := hq
  unfold jetValue
  rw [descend_site,descend_site,descend_site,descend_site]
  change _ + (r+s*ε) * (A.inclusion α u).val.val.1 w + ε * g.val.val.1 w -
    d * a.val.val.1 w = _
  rw [h1,mul_one]

include T H ha in
theorem zero_of_primal {f : Plane → ℝ} {p : Plane → Plane} (P : Primal (body v z) f p)
    (w : A.ZeroSpace α) (hw : ∀ x, descend w (p x) = 0) : w = 0 := by
  have he : EqOn (descend w) (fun _ => (0:ℝ)) (interior (body v z)) := by
    rw [← P.image T.target]
    rintro _ ⟨x,rfl⟩
    exact hw x
  have hc : closure (interior (body v z)) = body v z := by
    rw [T.target.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,T.target.inside⟩,T.target.compact.isClosed.closure_eq]
  have hz : EqOn (descend w) (fun _ => (0:ℝ)) (body v z) := by
    exact he.of_subset_closure (H.descent ha w) continuousOn_const interior_subset (by rw [hc])
  apply xext
  intro x
  change w.val.val.1 x = 0
  rw [← descend_site]
  exact hz (show A.point x ∈ body v z from by rw [← H.2]; exact mem_range_self x)

#print axioms residual_value
#print axioms zero_of_primal
end PolarVolumes.LocalLift
