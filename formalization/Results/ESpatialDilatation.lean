import Results.ESpatialSuper
import Results.ESpatialPair
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {β : ℝ}

lemma point_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → SectionSpace β W} (h : DifferentiableAt ℝ F 0)
    (h0 : ∀ x, HasFDerivAt (fun a => readAt (F a) x) (0 : X →L[ℝ] W) 0) :
    HasFDerivAt F (0 : X →L[ℝ] SectionSpace β W) 0 := by
  refine h.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro t
  apply sections_ext
  intro x
  have eq := ((atPoint (weight β) W ⟨x⟩).hasFDerivAt.comp (0:X) h.hasFDerivAt).unique (h0 x)
  exact congrArg (fun B : X →L[ℝ] W => B t) eq

theorem dilated_lift (b : SectionSpace β V) {g : V × Z → W} (hg : ContDiff ℝ ∞ g)
    (hz : ∀ x, g (readAt b x,0) = 0)
    (hd : ∀ x, HasFDerivAt (fun z => g (readAt b x,z)) (0 : Z →L[ℝ] W) 0) :
    ∃ F : SectionSpace β V × SectionSpace β Z → SectionSpace β W,
      ContDiff ℝ ∞ F ∧ F 0 = 0 ∧
      HasFDerivAt (fun z => F (0,z)) (0 : SectionSpace β Z →L[ℝ] SectionSpace β W) 0 ∧
      ∀ a x, readAt (F a) x = g (readAt b x + readAt a.1 x, readAt a.2 x) := by
  obtain ⟨L,hL⟩ := join_exists (V:=V) (W:=Z) β
  let φ (a : SectionSpace β V × SectionSpace β Z) := (b+a.1,a.2)
  have hs : ContDiff ℝ ∞ φ := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  let F := (substField (weight β) hg) ∘ L ∘ φ
  have hf : ContDiff ℝ ∞ F := (subst_smooth (weight β) hg).comp (L.contDiff.comp hs)
  have hv (a) (x : E) : readAt (F a) x = g (readAt b x + readAt a.1 x, readAt a.2 x) := by
    change g (readAt (L (φ a)) x) = _
    rw [hL]; rfl
  refine ⟨F,hf,?_,?_,hv⟩
  · apply sections_ext
    intro x
    rw [hv]
    change g (readAt b x + 0,0) = 0
    rw [add_zero,hz]
  refine point_zero ((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _) ?_
  intro x
  have he : (fun z => readAt (F (0,z)) x) = (fun z => g (readAt b x, z)) ∘ atPoint (weight β) Z ⟨x⟩ := by
    funext z
    rw [hv]
    change g (readAt b x + 0,readAt z x) = _
    rw [add_zero]
    rfl
  rw [he]
  have dt : HasFDerivAt (fun z => g (readAt b x,z)) (0 : Z →L[ℝ] W)
      (atPoint (weight β) Z ⟨x⟩ (0:SectionSpace β Z)) := hd x
  refine (dt.comp _ (atPoint (weight β) Z ⟨x⟩).hasFDerivAt).congr_fderiv ?_
  ext
  simp

#print axioms dilated_lift
end PolarVolumes.Spatial
