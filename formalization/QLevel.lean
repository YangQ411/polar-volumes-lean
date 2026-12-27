import Results.PlusQMetric

noncomputable section
namespace P2Q
open PolarVolumes PolarVolumes.Analytic PolarVolumes.Plus.Quadratic
open LinkIntegral Dynamics ConeHessian Set MeasureTheory TopologicalSpace
open Reduction.Patch (Coord U)
open scoped ContDiff Real Matrix Classical Manifold
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 32000
set_option synthInstance.maxHeartbeats 800000

-- A free chart family. No diagram, cone presentation or total volume enters.
abbrev Field := Domain → Domain →L[ℝ] Domain →L[ℝ] ℝ
abbrev Form := Domain → Domain [⋀^Fin 1]→L[ℝ] ℝ
variable {M : Type} [TopologicalSpace M] {J : Type}
    (D : J → OpenPartialHomeomorph M Coord)
    (g : J → Field) (ξ : J → Domain → Domain) (η : J → Form)

def change (i j : J) (x : Domain) :=
  modelEquiv (D j ((D i).symm (modelEquiv.symm x)))

def ChartMetric : Prop :=
  (∀ p : M, ∃ i, p ∈ (D i).source) ∧
  (∀ i y, y ∈ (D i).target) ∧
  (∀ i u w, ContDiff ℝ ∞ (fun x => g i x u w)) ∧
  (∀ i x u w, g i x u w = g i x w u) ∧
  (∀ i x u, u ≠ 0 → 0 < g i x u u) ∧
  ∀ i j x, modelEquiv.symm x ∈ ((D i).symm.trans (D j)).source →
    let F := change D i j
    ContDiffAt ℝ ∞ F x ∧ ∀ u w, g i x u w = g j (F x) (fderiv ℝ F x u) (fderiv ℝ F x w)

def ChartContact : Prop :=
  (∀ i, ContDiff ℝ ∞ (ξ i) ∧ (∀ u, ContDiff ℝ ∞ (fun x => η i x ![u])) ∧
    (∀ x u, η i x ![u] = g i x (ξ i x) u) ∧
    (∀ x, g i x (ξ i x) (ξ i x) = 1) ∧
    (∀ x u, (η i x ![u] = 1 ∧ ∀ w, extDeriv (η i) x ![u,w] = 0) ↔ u = ξ i x) ∧
    (∀ x u, u ≠ 0 → η i x ![u] = 0 →
      ∃ w, η i x ![w] = 0 ∧ 0 < extDeriv (η i) x ![u,w])) ∧
  ∀ i j x, modelEquiv.symm x ∈ ((D i).symm.trans (D j)).source →
    let F := change D i j
    fderiv ℝ F x (ξ i x) = ξ j (F x) ∧
    ∀ u, η i x ![u] = η j (F x) ![fderiv ℝ F x u]

def GramVolume [MeasurableSpace M] (ν : Measure M) : Prop :=
  (inferInstance : MeasurableSpace M) = borel M ∧ IsFiniteMeasure ν ∧
  ∀ i (B : Set M), MeasurableSet B → B ⊆ (D i).source →
    ∀ (F : Domain → Domain) (V : Set Domain), MeasurableSet V → InjOn F V →
      (∀ x ∈ V, DifferentiableAt ℝ F x) → F '' V = modelEquiv '' (D i '' B) →
      ν B = ∫⁻ x in V, ENNReal.ofReal (Real.sqrt (Matrix.of fun a b =>
        g i (F x) (fderiv ℝ F x (frame a)) (fderiv ℝ F x (frame b))).det)

abbrev Y := Moment.target ray
abbrev L := Section.level (Section.potential chartData)
abbrev dataQ := Section.potential_data covered chartData
abbrev atlasQ := Section.levelSpace dataQ positive covered
abbrev K := Patch ray × U
abbrev DQ (i : K) := chart chartData covered positive i.1 i.2
def gQ (i : K) : Field := fun x =>
  let F := liftChart chartData covered positive i.1 i.2 modelEquiv
  (Levi.normalizedMetric (chartData.choose ∘ i.1.write) (F x)).bilinearComp
    (fderiv ℝ F x) (fderiv ℝ F x)
abbrev xiQ (i : K) := levelXi chartData covered positive i.1 i.2 modelEquiv
abbrev etaQ (i : K) := levelEta chartData covered positive i.1 i.2 modelEquiv

theorem levelFacts : Section.SmoothLevel dataQ positive covered ∧
    T2Space L ∧ SecondCountableTopology L ∧ PathConnectedSpace L ∧ Nonempty L := by
  obtain ⟨_,_,_,_,_,h₁,h₂,h₃,h₄,_,_,_,_,hr,_⟩ := sphereRatio.1
  exact ⟨hr.1,h₁,h₂,h₃,h₄⟩

theorem smoothQ :
    letI := atlasQ
    CompactSpace L ∧ ConnectedSpace L ∧ T2Space L ∧ SecondCountableTopology L ∧
    IsManifold 𝓘(ℝ,Coord) ∞ L ∧ Module.finrank ℝ Coord = 5 ∧
    IsManifold 𝓘(ℝ,W) ∞ Y ∧
    ContMDiff 𝓘(ℝ,Coord) 𝓘(ℝ,W) ∞ (Subtype.val : L → Y) ∧
    ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,Coord) ∞ (Section.project dataQ) ∧
    (∀ x : L, Function.Injective (mfderiv 𝓘(ℝ,Coord) 𝓘(ℝ,W) (Subtype.val : L → Y) x)) ∧
    (∀ p : L, ∃ i : K, chartAt Coord p = DQ i) := by
  let _ := atlasQ
  obtain ⟨hs,h₁,h₂,h₃,_⟩ := levelFacts
  obtain ⟨hc,hm,hd,hy,_,he,hp,hinj,_⟩ := hs
  refine ⟨isCompact_iff_compactSpace.mp hc,inferInstance,h₁,h₂,hm,hd,hy,he,hp,hinj,?_⟩
  intro p
  obtain ⟨P,a,h⟩ := atlasQ.chart_mem_atlas p
  exact ⟨(P,a),h⟩

theorem qMetric : ChartMetric DQ gQ := by
  refine ⟨?_,fun i => chart_full chartData covered positive i.1 i.2,
    fun i => metric_smooth chartData covered positive i.1 i.2 modelEquiv,
    fun i => metric_symmetric chartData covered positive i.1 i.2 modelEquiv,
    fun i => metric_pos chartData covered positive i.1 i.2 modelEquiv,?_⟩
  · intro p
    obtain ⟨P,a,e⟩ := atlasQ.chart_mem_atlas p
    have h := atlasQ.mem_chart_source p
    rw [e] at h
    exact ⟨(P,a),h⟩
  · intro i j x hx
    exact ⟨switch_smooth chartData covered positive i.1 j.1 i.2 modelEquiv j.2 modelEquiv hx,
      ((einstein_atlas chartData covered positive i.1 i.2 modelEquiv).2.2.2.1
        j.1 j.2 modelEquiv x hx).1⟩

theorem qContact : ChartContact DQ gQ xiQ etaQ := by
  have h := (contact_torus chartData covered positive equivariant).2.2.2.2.2.2.2.2
  constructor
  · intro i
    obtain ⟨hs,ha,_,he,hu,hr,hn,_⟩ := h.1 i.1 i.2 modelEquiv
    refine ⟨hs,ha,he,hu,hr,?_⟩
    intro x u hne hz
    obtain ⟨w,hw,_,hp⟩ := hn x u hne hz
    exact ⟨w,hw,hp⟩
  · intro i j x hx
    have o := (h.2 i.1 j.1 i.2 modelEquiv j.2 modelEquiv).1 x hx
    exact ⟨o.1,o.2.1⟩

theorem qVolume :
    ∃ ν : Measure L, GramVolume DQ gQ ν ∧
      (ν univ).toReal / π^3 = (46 + 13 * Real.sqrt 13) / 324 := by
  obtain ⟨ν,hν,_⟩ := sphereRatio.2.2
  obtain ⟨law,_,_,sphere,_,_,_,_,_,ratio,_⟩ := hν
  refine ⟨ν,⟨law.1,law.2.2.1,fun i => law.2.1 i.1 i.2 modelEquiv⟩,?_⟩
  unfold MetricRatio at ratio
  rw [sphere] at ratio
  exact ratio.trans realized.1.2

#check Field
#print axioms Field
#check Form
#print axioms Form
#check change
#print axioms change
#check ChartMetric
#print axioms ChartMetric
#check ChartContact
#print axioms ChartContact
#check GramVolume
#print axioms GramVolume
#check Y
#print axioms Y
#check L
#print axioms L
#check dataQ
#print axioms dataQ
#check atlasQ
#print axioms atlasQ
#check K
#print axioms K
#check DQ
#print axioms DQ
#check gQ
#print axioms gQ
#check xiQ
#print axioms xiQ
#check etaQ
#print axioms etaQ
#check levelFacts
#print axioms levelFacts
#check smoothQ
#print axioms smoothQ
#check qMetric
#print axioms qMetric
#check qContact
#print axioms qContact
#check qVolume
#print axioms qVolume
end P2Q
