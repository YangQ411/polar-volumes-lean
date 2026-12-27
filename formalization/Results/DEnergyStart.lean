import Results.TraceAssembly
import Results.WeightCorrection
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 13000
set_option synthInstance.maxHeartbeats 350000

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (hg : GoodCone.good v F.next)
    (T : Target (body v z))

include hz hg in
/-- At the entropy reference the smooth correction and its derivative both vanish.
The genuine initial primal potential is normalized by a scalar shift. -/
theorem entropy_start :
    ∃ (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
      (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
      (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
      (b : ℝ),
      let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height T.compact
      let f := fun x => U.ψ x - b
      PathData (body v z) f U.q ∧ First f U.q U.q 0 0 ∧ Normalized f f U.q := by
  have dh (y : Plane) (_ : y ∈ body v z) : HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y := by
    rw [show cot 0 = 0 from map_zero cotL]
    exact hasFDerivAt_const (0:ℝ) y
  have dk (y : Plane) (_ : y ∈ body v z) : ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y :=
    contDiffAt_const
  have hd (y : Plane) (hy : y ∈ body v z) :
      0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y := by
    have eq : fderiv ℝ (fun _ : Plane => (0:Plane)) = (fun _ => 0) := by
      funext x
      exact (hasFDerivAt_const (0:Plane) x).fderiv
    rw [eq]
    exact Weight.reference_pos v F z hv hz hg y hy
  let V := Reference.barrier v F z T height hv
  let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height T.compact
  have he : U = V := by
    simp [U,V,Weight.asBarrier,Reference.barrier,
      show Weight.potential v z (fun _ => 0) = Reference.u v z from by funext y; simp [Weight.potential],
      show Weight.grad v F z (fun _ => 0) = Reference.g v F z from by funext y; simp [Weight.grad]]
  obtain ⟨_,hr⟩ := Reference.bounded v F z T height hv hz hg
  obtain ⟨b,B,hm,hp⟩ := normalize T V.primal hr
  have H := path_data T B hp hm
  refine ⟨dh,dk,hd,b,?_⟩
  change PathData (body v z) (fun x => U.ψ x - b) U.q ∧
    First (fun x => U.ψ x - b) U.q U.q 0 0 ∧
    Normalized (fun x => U.ψ x - b) (fun x => U.ψ x - b) U.q
  rw [he]
  exact ⟨H,H.start⟩

#check @entropy_start
#print axioms entropy_start
end PolarVolumes.LocalLift
