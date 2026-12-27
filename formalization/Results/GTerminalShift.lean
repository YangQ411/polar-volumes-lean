import Results.GPathSolved
import Results.CompactCriterion
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter Input Label
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 440000


namespace JunctionScale
variable {ι : Type} [Fintype ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

theorem shift {Y : Target (body v z)} {f : Plane → ℝ} {p : Plane → Plane}
    (R : Reconstructed height hv Y f p) (b : ℝ) :
    Reconstructed height hv Y (fun x => f x - b) p := by
  obtain ⟨h,k,dh,dk,hd,hf,hp⟩ := R
  let U := Weight.asBarrier v F z h k hv dh dk hd height Y.compact
  let g := fun y => h y + b
  have dg : ∀ y ∈ body v z, HasFDerivAt g (cot (k y)) y :=
    fun y hy => (dh y hy).add_const b
  let V := Weight.asBarrier v F z g k hv dg dk hd height Y.compact
  have eq (x : Plane) : V.q x = U.q x :=
    V.inj (V.mem x) (U.mem x) ((V.right x).trans (U.right x).symm)
  refine ⟨g,k,dg,dk,hd,?_,(funext eq).trans hp⟩
  funext x
  rw [← hf]
  change V.ψ x = U.ψ x - b
  rw [Barrier.ψ,Barrier.ψ,eq]
  change dot _ _ - Weight.potential v z g _ = dot _ _ - Weight.potential v z h _ - b
  unfold Weight.potential g
  ring

theorem smooth_solution {Y : Target (body v z)} {f : Plane → ℝ} {p : Plane → Plane}
    (R : Reconstructed height hv Y f p) : ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ p := by
  obtain ⟨h,k,dh,dk,hd,hf,hp⟩ := R
  let U := Weight.asBarrier v F z h k hv dh dk hd height Y.compact
  subst f p
  exact ⟨TraceRef.smooth_primal U U.primal,TraceRef.smooth_inverse U⟩

#print axioms smooth_solution
#print axioms shift
end JunctionScale
end PolarVolumes.LocalLift
