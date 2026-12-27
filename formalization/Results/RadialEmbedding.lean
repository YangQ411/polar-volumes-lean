import Results.RadialSmoothLink

noncomputable section
namespace PolarVolumes.Analytic.Section
open Set Moment Toric Area Comparison Transfer
open PentagonToric (Vec)
open Patch (radial)
open Reduction.Patch (Coord)
open scoped Classical ContDiff Topology Manifold

variable {ι : Type} [Fintype ι] {v : ι → Vec} {b : Plane} {Φ : target v → ℝ}
    (d : Data b Φ) (hp : ReebSlice.positive v (direction b))
    (hs : ∀ P : Patch v, ∀ z ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) z)
    (cov : Patch.Covering v)

include hs in
theorem embedded :
    letI := levelSpace d hp cov
    letI := Patch.analyticSpace cov
    let i : level Φ → target v := Subtype.val
    Topology.IsEmbedding i ∧
    ContMDiff 𝓘(ℝ,Coord) 𝓘(ℝ,W) ∞ i ∧
    ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,Coord) ∞ (project d) ∧
    ∀ x : level Φ, Function.Injective (mfderiv 𝓘(ℝ,Coord) 𝓘(ℝ,W) i x) := by
  let _ := levelSpace d hp cov
  let _ := Patch.analyticSpace cov
  let _ := manifold d hp cov
  let _ := target_manifold cov
  obtain ⟨E,hE,hE'⟩ := smooth_product d hp hs cov
  let i : level Φ → target v := Subtype.val
  have hi : ContMDiff 𝓘(ℝ,Coord) 𝓘(ℝ,W) ∞ i := by
    have hi : i = E ∘ (fun x => (0,x)) := by
      funext x
      rw [Function.comp_apply,hE,radial_zero]
    rw [hi]
    exact E.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hg : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,Coord) ∞ (project d) := by
    have hg : project d = fun y => (E.symm y).2 := by
      funext y
      rw [hE']
    rw [hg]
    exact E.symm.contMDiff.snd
  refine ⟨Topology.IsEmbedding.subtypeVal,hi,hg,?_⟩
  intro x
  have hm := mfderiv_comp x (hg.mdifferentiable (by simp) (i x)) (hi.mdifferentiable (by simp) x)
  have hid : project d ∘ i = id := funext (project_level d)
  intro u v huv
  have h : mfderiv 𝓘(ℝ,Coord) 𝓘(ℝ,Coord) (project d ∘ i) x u =
      mfderiv 𝓘(ℝ,Coord) 𝓘(ℝ,Coord) (project d ∘ i) x v := by
    rw [hm,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,huv]
  rw [hid,mfderiv_id] at h
  exact h

include d hp hs in
theorem submersion :
    letI := Patch.analyticSpace cov
    ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,ℝ) ∞ (time Φ) ∧
    ∀ x : target v, Function.Surjective (mfderiv 𝓘(ℝ,W) 𝓘(ℝ,ℝ) (time Φ) x) := by
  let _ := levelSpace d hp cov
  let _ := Patch.analyticSpace cov
  let _ := manifold d hp cov
  let _ := target_manifold cov
  obtain ⟨E,hE,hE'⟩ := smooth_product d hp hs cov
  have ht : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,ℝ) ∞ (time Φ) := by
    have ht : time Φ = fun y => (E.symm y).1 := by
      funext y
      rw [hE']
    rw [ht]
    exact E.symm.contMDiff.fst
  refine ⟨ht,?_⟩
  intro x
  let f : ℝ → target v := fun s => E (s,project d x)
  have hf : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,W) ∞ f :=
    E.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hid : time Φ ∘ f = id := by
    funext s
    simp only [Function.comp_apply,f,hE,time_radial d,time_level,add_zero,id_eq]
  let t := time Φ x
  have hx : f t = x := by
    change E (time Φ x,project d x) = x
    rw [← hE',E.apply_symm_apply]
  have hm := mfderiv_comp t (ht.mdifferentiable (by simp) (f t)) (hf.mdifferentiable (by simp) t)
  rw [← hx]
  intro w
  refine ⟨mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,W) f t w,?_⟩
  have hw : ∀ q : TangentSpace 𝓘(ℝ,ℝ) t,
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (time Φ ∘ f) t q : ℝ) = (q : ℝ) := by
    rw [hid,mfderiv_id]
    intro q
    rfl
  rw [hm] at hw
  exact hw w

end PolarVolumes.Analytic.Section

#print axioms PolarVolumes.Analytic.Section.embedded
#print axioms PolarVolumes.Analytic.Section.submersion
