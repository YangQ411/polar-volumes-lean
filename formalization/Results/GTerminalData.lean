import Results.GTerminalDensity
import Results.GTerminalCorrection
import Results.GTerminalDual
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter Input Label
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 440000


namespace JunctionScale
variable {ι I : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (H : Genuine v z A)


variable [Nonempty ι]

include H in
theorem from_reconstruction {Y : Target (body v z)} {f : Plane → ℝ} {p : Plane → Plane} {c : ℝ}
    (R : Reconstructed height hv Y f p) (he : ∀ x, jacobian p x = 9 * Real.exp (c - 3 * f x)) :
    ∃ D : Label.Data v F z, Label.Regular v F z D.h D.k ∧
      (∀ y ∈ body v z, entropy v z y + D.h y = 3 * Input.dual f y + c) ∧
      let S := D.primal hz hv height
      (∀ x, S.q x = p ((1/3:ℝ) • x)) ∧ (∀ x, S.ψ x = 3 * f ((1/3:ℝ) • x) - c) := by
  obtain ⟨h,k,dh,dk,hd,hf,hp,g,hg,hg0,dg⟩ := R.ambient H
  let U := Weight.asBarrier v F z h k hv dh dk hd height Y.compact
  subst f p
  have hu : ∀ y ∈ body v z, entropy v z y + correction v z g c y = 3 * U.u y + c :=
    scale_value v z h g c hg0
  have hx : ∀ y ∈ body v z, G v F z (field F z g) y = (3:ℝ) • U.g y :=
    scale_gradient (F:=F) k g dg
  obtain ⟨h1,h2,h3⟩ := smooth (z:=z) hv hg c
  have eqn : ∀ y ∈ interior (body v z), (fderiv ℝ (G v F z (field F z g)) y).det =
      Real.exp (dot (G v F z (field F z g) y) y - (entropy v z y + correction v z g c y)) := by
    intro y hy
    have hh : G v F z (field F z g) =ᶠ[𝓝 y] (fun x => (3:ℝ) • U.g x) :=
      (isOpen_interior.eventually_mem hy).mono fun x h => hx x (interior_subset h)
    rw [hh.fderiv_eq,hx y (interior_subset hy),hu y (interior_subset hy)]
    exact compact_det U he y hy
  let D : Label.Data v F z := ⟨correction v z g c,field F z g,
    fun _ _ => Eventually.of_forall (fun x => ⟨h1.contDiffAt,h2.contDiffAt,h3 x⟩),eqn⟩
  refine ⟨D,?_,?_,identifies height hv hz U D c hu hx⟩
  · exact (regular_iff hv (fun y hy => (D.smooth y hy).self_of_nhds.1.continuousAt)
      (fun y hy => (D.smooth y hy).self_of_nhds.2.1)).mpr D.equation
  · intro y hy
    exact (hu y hy).trans (by rw [← dual_value U Y hy])

#print axioms from_reconstruction
end JunctionScale
end PolarVolumes.LocalLift
