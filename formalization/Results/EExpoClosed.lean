import Results.EExpoActual
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

open OpenPath

theorem from_interior (a : LiftDomain v z s) (hs : IsOpen s) (U : Barrier (body v z))
    (f g : Z → ℝ) (hf : ContinuousOn f (closure (domain a.T a.q₀ s)))
    (hg : ContinuousOn g (closure (domain a.T a.q₀ s)))
    (he : ∀ w ∈ domain a.T a.q₀ s, liftPoint a.T a.q₀ w ∈ interior (body v z) → f w = g w) :
    EqOn f g (closure (domain a.T a.q₀ s)) := by
  have hi : s ∩ sector a.T a.q₀ ⊆ body v z := by
    rw [Patch.sector_eq v z a.patch s a.corner_in]
    exact inter_subset_right
  have ho := domain_open a.T a.q₀ hs
  have h : EqOn f g (domain a.T a.q₀ s) := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) ?_ ho (hf.mono subset_closure) (hg.mono subset_closure)
    filter_upwards [pull_ae a.T a.q₀ hs hi (Oscillation.ae_inside U.convex),
      ae_restrict_mem ho.measurableSet] with w hw hx using he _ hx hw
  exact h.of_subset_closure hf hg subset_closure (Subset.refl _)

def Good (B : OpenPath.Block ℝ) := 0 < B.a ∧ 0 < determinant B

theorem closed_good (a : LiftDomain v z s) (hs : IsOpen s) (U : Barrier (body v z))
    (B : Z → OpenPath.Block ℝ) (g : Z → ℝ)
    (hb : ∀ w ∈ closure (domain a.T a.q₀ s), SmoothBlock B w)
    (hg : ContinuousOn g (closure (domain a.T a.q₀ s)))
    (hp : ∀ w ∈ closure (domain a.T a.q₀ s), 0 < g w)
    (he : ∀ w ∈ domain a.T a.q₀ s, liftPoint a.T a.q₀ w ∈ interior (body v z) →
      determinant (B w) = g w ∧ 0 < (B w).a) :
    ∀ w ∈ closure (domain a.T a.q₀ s), determinant (B w) = g w ∧ Good (B w) := by
  have hd : ContinuousOn (fun w => determinant (B w)) (closure (domain a.T a.q₀ s)) :=
    fun w hw => (hb w hw).det.continuousAt.continuousWithinAt
  have ha : ContinuousOn (fun w => (B w).a) (closure (domain a.T a.q₀ s)) :=
    fun w hw => (hb w hw).1.continuousAt.continuousWithinAt
  intro w hw
  have eq : determinant (B w) = g w := from_interior a hs U _ _ hd hg (fun x hx h => (he x hx h).1) hw
  have ht : 0 < determinant (B w) := eq.symm ▸ hp w hw
  have hn : |(B w).a| = (B w).a := from_interior a hs U
    (fun x => |(B x).a|) (fun x => (B x).a) ha.abs ha
    (fun x hx h => abs_of_pos (he x hx h).2) hw
  have ha₀ : 0 ≤ (B w).a := abs_eq_self.mp hn
  refine ⟨eq,lt_of_le_of_ne ha₀ ?_,ht⟩
  intro e
  rw [determinant,← e,zero_mul] at ht
  nlinarith [sq_nonneg (B w).c,sq_nonneg (B w).e]

#print axioms closed_good
end Expo
end PolarVolumes.LocalLift
