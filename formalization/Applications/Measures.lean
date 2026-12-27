import Results
import Lean
/- Independent consumer checks. No project source imports this file. -/
noncomputable section
namespace PolarVolumes.HConsumer

open Analytic Analytic.Patch Analytic.LinkIntegral Area Set MeasureTheory Transverse
open ConeHessian Comparison Truncation
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Analytic.Section (level omitted)
open scoped ContDiff Real Matrix Classical IntermediateField
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 28000
set_option synthInstance.maxHeartbeats 550000

section Common
variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S) (cov : Covering v)
    (hp : ReebSlice.positive v (direction z))

/-- Test the Einstein curvature operator on the contact direction at each
two-facet stratum. The same chart must work for every predicate. -/
def Corner (i j : ι) : Prop :=
  ∃ (l : level c.choose) (P : Patch v) (a : U) (x : Domain),
    face l.val = {i,j} ∧ l.val ∉ Transfer.regularOrbit v ∧
    l ∈ (chart c cov hp P a).source ∧
    Intrinsic.point c cov hp P a modelEquiv x = l.val ∧
    let ξ := levelXi c cov hp P a modelEquiv x
    let α := levelEta c cov hp P a modelEquiv
    α x ![ξ] = 1 ∧ (∀ u, extDeriv α x ![ξ,u] = 0) ∧
    (∀ u, α x ![u] = levelMetric c cov hp P a modelEquiv x ξ u) ∧
    fderiv ℝ (liftChart c cov hp P a modelEquiv) x ξ =
      Complex.I • P.eulerField z (liftChart c cov hp P a modelEquiv x) ∧
    ∃ B, Intrinsic.IsCurvatureOf c cov hp P a modelEquiv x ξ ξ B ∧
      LinearMap.trace ℝ Domain B = 4

theorem corner (ht : ∀ i, (v i).2.2 = 1) (next : ι → ι)
    (ha : levelFaces c = labels next) (geom : Intrinsic.Geometry c cov hp)
    (torus : ContactTorus c cov hp) (i : ι) : Corner c cov hp i (next i) := by
  have h : ({i,next i} : Set ι) ∈ levelFaces c := by
    rw [ha]
    exact ⟨i,Subset.rfl⟩
  obtain ⟨l,hl⟩ := h
  change face l.val = {i,next i} at hl
  have exc : l.val ∉ Transfer.regularOrbit v := by
    intro hr
    have he := (generic_iff cov ht l.val).mpr (hr (Analytic.height v ht))
    have hi : i ∈ face l.val := by rw [hl]; simp
    rw [he] at hi
    exact False.elim hi
  obtain ⟨cover,lev⟩ := geom.2.2.1
  obtain ⟨P,a,x,hs,hx⟩ := cover l
  obtain ⟨_,_,_,_,_,_,_,_,hc,_⟩ := torus
  obtain ⟨_,_,lift,dual,norm,unique,_,_⟩ := hc P a modelEquiv
  let ξ := levelXi c cov hp P a modelEquiv x
  obtain ⟨_,_,_,pull,_,_,_,curv⟩ := lev P a modelEquiv x
  obtain ⟨⟨B,hB,_⟩,_,trace⟩ := curv ξ ξ
  obtain ⟨unit,kernel⟩ := (unique x ξ).mpr rfl
  refine ⟨l,P,a,x,hl,exc,hs,hx,unit,kernel,dual x,lift x,B,hB,?_⟩
  rw [trace B hB,pull ξ ξ]
  exact (congrArg (fun a : ℝ => 4*a) (norm x)).trans (mul_one _)

def TestMass (F : Fan ι) (n : ℕ) (μ : Measure (level c.choose)) : Prop :=
  RiemannianMeasure c cov hp μ ∧ μ (omitted c.choose) = 0 ∧
  coneMeasure c μ (Transfer.regularOrbit v)ᶜ = 0 ∧
  6 * (coneMeasure c μ (Transfer.ball (radiusOf c))).toReal = (μ univ).toReal ∧
  (μ univ).toReal = 6 * (2*π)^3 * (volume (metricCut F z)).toReal ∧
  6 * (volume (trunc F z 1)).toReal = 2 * F.polarArea z ∧
  (μ univ).toReal / π^3 = 2 * F.polarArea z / 27 ∧
  ℚ⟮(μ univ).toReal / π^3⟯ = ℚ⟮F.polarArea z⟯ ∧
  Module.finrank ℚ ℚ⟮(μ univ).toReal / π^3⟯ = n ∧
  ∀ (P : Patch v) (θ : Space → Space),
    (μ univ).toReal = hamiltonianMass c P (direction z) θ ∧
    ∀ b ∈ ReebSlice.slice v, (μ univ).toReal ≤ hamiltonianMass c P b θ ∧
      ((μ univ).toReal = hamiltonianMass c P b θ ↔ b = direction z)

theorem mass {F : Fan ι} {n : ℕ} (μ : Measure (level c.choose))
    (h : GeometricMinimum c cov hp) (e : ExactVolume c cov hp F n μ) :
    TestMass c cov hp F n μ := by
  obtain ⟨law,_,null,sphere,_,_,trial,cut,unit,ratio,_,field,_,degree⟩ := e
  obtain ⟨_,riem,_,_,om,_,radial,_⟩ := law
  rw [MetricRatio,sphere] at ratio field degree
  refine ⟨riem,om,null,radial,cut,unit,ratio,field,degree,?_⟩
  intro P θ
  have hm : (μ univ).toReal = hamiltonianMass c P (direction z) θ :=
    trial.trans (hamiltonian_mass c P (direction z) θ).symm
  refine ⟨hm,?_⟩
  intro b hb
  rw [hm]
  exact (((h.2.2.2.2 P).2.2.2 b hb).2.2 θ).2

def PeriodTest : Prop :=
  (∀ s, (∀ l, Dynamics.action c.choose c.choose_spec.2.1 (radians s) l = l) ↔
    ∀ i, ∃ k : ℤ, s i = 2*π*k) ∧
  ∀ s, Dynamics.orbit c.choose c.choose_spec.2.1 z s =
    Dynamics.action c.choose c.choose_spec.2.1 (radians (s • direction z))

theorem periods (a : ContactTorus c cov hp) : PeriodTest c := by
  obtain ⟨_,_,_,_,lattice,flow,_⟩ := a
  exact ⟨lattice,flow⟩

end Common

/-- No external metric, measure, terminal datum, or existence assumption. -/
theorem pentagon :
    let s := chosenP.seed
    let S := s.D.primal s.hz GoodCone.Pentagon.dual_eq PentagonToric.height_one
    (∀ x, S.q ((3:ℝ) • x) = s.p x ∧
      Input.jacobian s.p x = 9 * Real.exp (-S.ψ ((3:ℝ) • x))) ∧
    (∀ x, S.ψ x = 3 * s.f ((1/3:ℝ) • x) - s.scalar) ∧
    PolarMinimum PentagonGeometry.fan chosenP.center ∧
    RadialStructure s.chart Pentagon.covered s.hp ∧
    (∀ i, Corner s.chart Pentagon.covered s.hp i (PentagonToric.nextIndex i)) ∧
    PeriodTest s.chart ∧
    ReebSlice.slice PentagonToric.ray = direction '' interior PentagonGeometry.fan.body ∧
    direction chosenP.center = ![3*chosenP.center 0,3*chosenP.center 1,3] ∧
    ∃ μ, TestMass s.chart Pentagon.covered s.hp PentagonGeometry.fan 11 μ := by
  intro s S
  obtain ⟨he,hm,scale⟩ := PentagonToric.metricExistence
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,_,geom,_,hr,_⟩ := he.2.2
  obtain ⟨_,_,sl,eb,hg⟩ := PentagonToric.minimizingReeb
  obtain ⟨_,_,_,μ,hv,_⟩ := PentagonToric.sphereRatio
  exact ⟨scale,s.terminal.psi,hm,hr,
    corner chosenP.seed.chart Pentagon.covered chosenP.seed.hp PentagonToric.height_one
      PentagonToric.nextIndex ha geom hg.2.1,
    periods chosenP.seed.chart Pentagon.covered chosenP.seed.hp hg.2.1,
    sl,eb,μ,mass chosenP.seed.chart Pentagon.covered chosenP.seed.hp μ hg hv⟩

/-- No external metric, measure, terminal datum, or existence assumption. -/
theorem hexagon :
    let s := chosenH.seed
    let S := s.D.primal s.hz GoodCone.Hexagon.dual_eq HexagonToric.height_one
    (∀ x, S.q ((3:ℝ) • x) = s.p x ∧
      Input.jacobian s.p x = 9 * Real.exp (-S.ψ ((3:ℝ) • x))) ∧
    (∀ x, S.ψ x = 3 * s.f ((1/3:ℝ) • x) - s.scalar) ∧
    PolarMinimum HexagonFan.fan ![1,3*chosenH.root] ∧
    RadialStructure s.chart Hexagon.covered s.hp ∧
    (∀ i, Corner s.chart Hexagon.covered s.hp i (HexagonToric.nextIndex i)) ∧
    PeriodTest s.chart ∧
    ReebSlice.slice HexagonToric.ray = direction '' interior HexagonFan.fan.body ∧
    chosenH.root ∈ Ioo (0:ℝ) 1 ∧ HexagonExact.poly chosenH.root = 0 ∧
    direction ![1,3*chosenH.root] = ![3,9*chosenH.root,3] ∧
    ![direction ![1,3*chosenH.root] 2,direction ![1,3*chosenH.root] 0,direction ![1,3*chosenH.root] 1] =
      ![3,3,9*chosenH.root] ∧
    ∃ μ, TestMass s.chart Hexagon.covered s.hp HexagonFan.fan 3 μ ∧
      (μ univ).toReal / π^3 = (-20*chosenH.root^2 + 52*chosenH.root + 20)/243 := by
  intro s S
  obtain ⟨he,hm,scale⟩ := HexagonToric.metricExistence
  obtain ⟨_,_,_,_,_,_,_,_,_,ha,_,geom,_,hr,_⟩ := he.2.2
  obtain ⟨_,_,sl,hi,poly,eb,perm,hg⟩ := HexagonToric.minimizingReeb
  obtain ⟨_,_,_,μ,⟨hv,hf⟩,_⟩ := HexagonToric.sphereRatio
  refine ⟨scale,s.terminal.psi,hm,hr,
    corner chosenH.seed.chart Hexagon.covered chosenH.seed.hp HexagonToric.height_one
      HexagonToric.nextIndex ha geom hg.2.1,
    periods chosenH.seed.chart Hexagon.covered chosenH.seed.hp hg.2.1,
    sl,hi,poly,eb,perm,μ,mass chosenH.seed.chart Hexagon.covered chosenH.seed.hp μ hg hv,?_⟩
  rw [MetricRatio,hv.2.2.2.1] at hf
  exact hf

#print axioms corner
#print axioms mass
#print axioms periods
#print axioms pentagon
#print axioms hexagon
end PolarVolumes.HConsumer
