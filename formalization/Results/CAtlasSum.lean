import Results.CAtlasCompact
import Results.CAtlasReverse
noncomputable section
namespace PolarVolumes.Schauder
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 16000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {α M N : ℝ}

theorem Jet.plus {f g : E → ℝ} (hf : Jet U α M f) (hg : Jet U α N g)
    (ho : IsOpen U) : Jet U α (M+N) (f+g) := by
  have h (x) (hx : x ∈ U) : fderiv ℝ (f+g) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (((hf.1 y hy).1.hasFDerivAt).add ((hg.1 y hy).1.hasFDerivAt)).fderiv
  have d (x) (hx : x ∈ U) : HasFDerivAt (fderiv ℝ (f+g))
      (fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x) x :=
    (((hf.1 x hx).2.1.hasFDerivAt).add ((hg.1 x hx).2.1.hasFDerivAt)).congr_of_eventuallyEq (h x hx)
  constructor
  · intro x hx
    obtain ⟨a,b,c,e,t⟩ := hf.1 x hx
    obtain ⟨a',b',c',e',t'⟩ := hg.1 x hx
    refine ⟨a.add a',(d x hx).differentiableAt,(abs_add_le _ _).trans (add_le_add c c'),?_⟩
    rw [(d x hx).fderiv,(h x hx).eq_of_nhds,Pi.add_apply]
    exact ⟨(norm_add_le _ _).trans (add_le_add e e'),(norm_add_le (_ : E →L[ℝ] E →L[ℝ] ℝ) _).trans (add_le_add t t')⟩
  intro x hx y hy
  rw [(d x hx).fderiv,(d y hy).fderiv,add_sub_add_comm,add_mul]
  exact (norm_add_le (_ : E →L[ℝ] E →L[ℝ] ℝ) _).trans (add_le_add (hf.2 _ hx _ hy) (hg.2 _ hx _ hy))

open LocalLift LocalLift.Sobolev
theorem particular_jet {f : LiftEuclideanFour → ℝ} {V : Set Z}
    (hf : Jet univ α M f) (ha : 0 < α) (hm : 0 ≤ M) :
    Jet V α (M * affineFactor α ‖fourEquiv.toContinuousLinearMap‖) (f ∘ fourEquiv) := by
  have h := hf.affine isOpen_univ (g:=fourEquiv) (L:=fourEquiv.toContinuousLinearMap)
    (fun _ => fourEquiv.hasFDerivAt) ha hm
  exact h.local_eq (fun _ _ => trivial) (isOpen_univ.preimage fourEquiv.continuous) (fun _ _ => rfl) le_rfl

#print axioms particular_jet
#print axioms Jet.plus
end PolarVolumes.Schauder