import Geo.ForwardLink
import Linear
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 32768
set_option maxRecDepth 3000

open P3A P2B P3
variable {X V : Type} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]

theorem symm_expV (u : E 3) : radiansEquiv.symm (expV u) = radians u := by
  have e := symm_orbit u 1
  rw [one_smul,show P2B.orbit u 1 = expV u by funext i; simp [P2B.orbit,expV]] at e
  exact e

variable {k : ℕ} {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form}
  [ChartedSpace V (ℝ × M)]

theorem Link.realAction (h : Link k D g ξ η a b ν)
    (fw : ∀ i, ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,ℝ × Domain) ∞ (A D i) (A D i).source)
    (bw : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ × Domain) 𝓘(ℝ,V) ∞ (A D i).symm (A D i).target) :
    let _ := h.coneAction
    ContMDiff (𝓘(ℝ,E 3).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
      (fun z : E 3 × (ℝ × M) => expV z.1 • z.2) := by
  let _ := h.coneAction
  let _ := h.coneContinuous
  dsimp only
  intro z
  let f := fun t : E 3 × (ℝ × M) => expV t.1 • t.2
  have cf : Continuous f :=
    (continuous_pi fun i => Circle.exp.continuous.comp ((continuous_apply i).comp
      continuous_fst)).smul continuous_snd
  obtain ⟨i,hi⟩ := h.metric.1 z.2.2
  obtain ⟨j,hj⟩ := h.metric.1 (f z).2
  have hc (t) : (f t).2 = a (radians t.1) t.2.2 := by
    simp only [f,h.cone_smul,symm_expV]
  have hi' : z.2 ∈ (A D i).source := ⟨trivial,by simpa using hi⟩
  have hj' : f z ∈ (A D j).source := ⟨trivial,by simpa using hj⟩
  let P := (𝓘(ℝ,E 3).prod 𝓘(ℝ,V))
  let R := fun t : E 3 × (ℝ × M) => A D i t.2
  have hR : ContMDiffAt P 𝓘(ℝ,ℝ × Domain) ∞ R z :=
    ((fw i).contMDiffAt ((A D i).open_source.mem_nhds hi')).comp z contMDiffAt_snd
  let K := fun t : E 3 × (ℝ × M) => (t.1,(R t).2)
  have hK : ContMDiffAt P 𝓘(ℝ,E 3 × Domain) ∞ K z :=
    (contMDiffAt_prod_module_iff K).mpr ⟨contMDiffAt_fst,(contMDiffAt_prod_module_iff R).mp hR |>.2⟩
  have e (t : E 3 × (ℝ × M)) (ht : t.2 ∈ (A D i).source) :
      (D i).symm (modelEquiv.symm (R t).2) = t.2.2 :=
    congrArg Prod.snd ((A D i).left_inv ht)
  have hs := (h.torus.2.2.2.2.2.2 i j).1 z.1 (R z).2 (by rw [e z hi',← hc]; exact hj)
  let Y := fun t : E 3 × (ℝ × M) => ((R t).1,inChart D a i j (radians t.1) (R t).2)
  have hkin := hs.contMDiffAt.comp z hK
  have hY : ContMDiffAt P 𝓘(ℝ,ℝ × Domain) ∞ Y z :=
    (contMDiffAt_prod_module_iff Y).mpr ⟨((contMDiffAt_prod_module_iff R).mp hR).1,
      hkin⟩
  have eq (t : E 3 × (ℝ × M)) (ht : t.2 ∈ (A D i).source) : Y t = A D j (f t) := by
    refine Prod.ext rfl ?_
    change inChart D a i j (radians t.1) (R t).2 = modelEquiv (D j (f t).2)
    rw [inChart,e t ht,hc]
  have hyz : Y z ∈ (A D j).target := eq z hi' ▸ (A D j).map_source hj'
  refine (((bw j).contMDiffAt ((A D j).open_target.mem_nhds hyz)).comp z hY).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt ((A D i).open_source.mem_nhds hi'),
    cf.continuousAt ((A D j).open_source.mem_nhds hj')] with t ht hu
  exact ((congrArg (A D j).symm (eq t ht)).trans ((A D j).left_inv hu)).symm

end Geo.Forward
#print axioms Geo.Forward.Link.realAction
