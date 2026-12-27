import Geo.ForwardAngle
import Linear
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 1300

open P3A P2B P3
variable {X V : Type} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]

theorem localSmooth (hs : Joint X V) (p : X) (u : E 3) (hu : expV u • p = p) :
    ContDiffAt ℝ ∞ (fun z : V × E 3 => loc (chartAt V p) (expV z.2) z.1)
      (chartAt V p p,u) := by
  let e := chartAt V p
  have hp : p ∈ e.source := mem_chart_source _ _
  have hfw : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e e.source := contMDiffOn_chart
  have hbw : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ e.symm e.target := contMDiffOn_chart_symm
  let z := (e p,u)
  have hi := (hbw.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))).comp z
    ((contDiffAt_fst : ContDiffAt ℝ ∞ Prod.fst z).contMDiffAt)
  unfold Joint at hs
  have hj := (hs _).comp z ((contDiffAt_snd.contMDiffAt).prodMk hi)
  have hm : expV z.2 • e.symm z.1 ∈ e.source := by
    change expV u • e.symm (e p) ∈ e.source
    rw [e.left_inv hp,hu]
    exact hp
  have h := (hfw.contMDiffAt (e.open_source.mem_nhds hm)).comp z hj
  exact h.contDiffAt

theorem atlasFacts (hs : Joint X V) (p : X) (g : T) (hg : g • p = p) :
    (∀ᶠ t : V × T in 𝓝 (chartAt V p p,g),
      DifferentiableAt ℝ (loc (chartAt V p) t.2) t.1) ∧
    ContinuousAt (fun t : V × T => fderiv ℝ (loc (chartAt V p) t.2) t.1)
      (chartAt V p p,g) := by
  let L : T → E 3 := fun t i => angle (g i) (t i)
  have hl : ContinuousAt L g := continuousAt_pi.mpr fun i =>
    (smooth_angle (g i)).continuousAt.comp (f := fun t : T => t i) (continuous_apply i).continuousAt
  have he (t) : expV (L t) = t := funext fun _ => exp_angle _ _
  let e := chartAt V p
  let F := fun t : V × E 3 => loc e (expV t.2) t.1
  let z := (e p,g)
  let K : V × T → V × E 3 := fun t => (t.1,L t.2)
  have hk : ContinuousAt K z := continuousAt_fst.prodMk (hl.comp (f := Prod.snd) (x := z) continuousAt_snd)
  have hf : ContDiffAt ℝ ∞ F (K z) := localSmooth hs p (L g) (by rw [he,hg])
  let I := ContinuousLinearMap.inl ℝ V (E 3)
  have hh : ∀ᶠ t in 𝓝 z, HasFDerivAt (loc e t.2) ((fderiv ℝ F (K t)).comp I) t.1 := by
    filter_upwards [hk.eventually ((hf.of_le (m:=1) (by simp)).eventually (by simp))] with t ht
    have q : HasFDerivAt (fun x => (x,L t.2)) I t.1 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have hd := (ht.differentiableAt (by simp)).hasFDerivAt.comp t.1 q
    have eq : (F ∘ (fun x => (x,L t.2))) = loc e t.2 := by
      funext x
      simp [F,he]
    rw [eq] at hd
    exact hd
  refine ⟨hh.mono fun _ h => h.differentiableAt,?_⟩
  have hm := ((hf.fderiv_right (m:=1) (by simp)).continuousAt.comp hk).clm_comp
    (continuousAt_const (y:=I))
  exact hm.congr (hh.mono fun _ h => h.fderiv.symm)

def atlas (hs : Joint X V) : Atlas T X V where
  c := chartAt V
  mem _ := mem_chart_source _ _
  diff p g hg := (atlasFacts hs p g hg).1
  joint p g hg := (atlasFacts hs p g hg).2

end Geo.Forward
#print axioms Geo.Forward.atlas

