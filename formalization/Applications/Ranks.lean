import Results
import Lean

noncomputable section
namespace PolarVolumes.IConsumer
open Analytic Analytic.Patch Analytic.Dynamics Analytic.LinkIntegral Area Set MeasureTheory
open Transverse ConeHessian Comparison Truncation GeneralRank Flow
open PentagonToric (Vec)
open Analytic.Section (level)
open scoped Real Matrix Classical IntermediateField
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 28000
set_option synthInstance.maxHeartbeats 550000

section
variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S) (cov : Covering v)
    (hp : ReebSlice.positive v (direction z))

def Orbits (r : ℕ) : Prop :=
  let A := action c.choose c.choose_spec.2.1
  let O := orbit c.choose c.choose_spec.2.1 z
  let U : Set (level c.choose) := {x | face x.val = ∅}
  Function.Injective A ∧
  Module.finrank ℚ (Submodule.span ℚ (range (direction z))) = r ∧
  (∀ s, O s = A (radians (s • direction z))) ∧
  range O = A '' range (flow (direction z)) ∧
  Nonempty (UnitAddTorus (Fin r) ≃ₜ ↥(closure (range O))) ∧
  U.Nonempty ∧ IsOpen U ∧ Dense U ∧
  (∀ x : level c.choose, Function.Injective (fun a => A a x) ↔ x ∈ U) ∧
  ∀ x ∈ U, Nonempty (UnitAddTorus (Fin r) ≃ₜ ↥(closure (range fun s => O s x)))

theorem orbits {r : ℕ} (hex : Nonempty (level c.choose)) (h : ActualRank c cov hp r) :
    Orbits c r := by
  obtain ⟨ht,hn,_,_,hg,ho,hd,hf,hs⟩ := h
  obtain ⟨ha,_,_,_,_,hr,_⟩ := ht
  letI := hex
  refine ⟨ha.injective,hn,hr,orbit_range c,hg.1,hd.nonempty,ho,hd,?_,fun x hx => (hf x hx).2.1⟩
  intro x
  refine ⟨?_,fun h => (hf x h).1⟩
  intro h
  change face x.val = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hinj,hfix⟩ := hs x i hi
  obtain ⟨a,b,hab⟩ := exists_pair_ne UnitAddCircle
  exact hab (hinj (h ((hfix a).trans (hfix b).symm)))

def Measured (F : Fan ι) (d p : ℕ) : Prop :=
  ∃ μ : Measure (level c.choose),
    RiemannianMeasure c cov hp μ ∧
    (∀ ν, RiemannianMeasure c cov hp ν → ν = μ) ∧
    Comparison.unit F z = 2 * F.polarArea z ∧
    (μ univ).toReal / π^3 = Comparison.unit F z / 27 ∧
    Module.finrank ℚ ℚ⟮(μ univ).toReal / π^3⟯ = d ∧
    2^(rankQ (direction z)-1) = p ∧
    Module.finrank ℚ ℚ⟮(μ univ).toReal / π^3⟯ ≠ 2^(rankQ (direction z)-1)

theorem measured {F : Fan ι} {r d p : ℕ}
    (h : GeometricMinimum c cov hp) (hr : ActualRank c cov hp r)
    (hd : DegreeDiscrepancy c cov hp F r d p) : Measured c cov hp F d p := by
  obtain ⟨⟨μ,hμ,_⟩,hpw,hs⟩ := hd
  obtain ⟨he,deg,ne⟩ := hs μ hμ
  have hu : Comparison.unit F z = 2 * F.polarArea z := hμ.2.2.2.2.2.2.2.2.1
  have hm : RiemannianMeasure c cov hp μ := hμ.1.2.1
  refine ⟨μ,hm,fun ν hv => h.2.2.1.unique hv hm,hu,?_⟩
  rw [hu,hr.2.1]
  rw [MetricRatio,hμ.2.2.2.1] at he deg ne
  exact ⟨he,deg,hpw,ne⟩
end

theorem pentagonRank :
    let z := chosenP.center
    PolarMinimum PentagonGeometry.fan z ∧
    (∀ a b u : ℚ, (a:ℝ) + b*z 0 + u*z 1 = 0 → a = 0 ∧ b = 0 ∧ u = 0) ∧
    direction z = ![3*z 0,3*z 1,3] ∧ Orbits chosenP.seed.chart 3 := by
  obtain ⟨he,hm,hc,hb,_,hr⟩ := PentagonToric.closureRank
  obtain ⟨_,_,_,_,_,_,_,_,hne,_⟩ := he.2.2
  exact ⟨hm,hc.2.2.2,hb,orbits _ _ _ hne hr⟩

theorem hexagonRank :
    let t := chosenH.root
    let b := direction ![1,3*t]
    PolarMinimum HexagonFan.fan ![1,3*t] ∧ t ∈ Ioo (0:ℝ) 1 ∧ 2*t^3-6*t^2+1 = 0 ∧
    (∀ u ∈ Ioo (0:ℝ) 1, 2*u^3-6*u^2+1 = 0 → u = t) ∧
    (∀ a d : ℚ, (a:ℝ)*3 + d*(9*t) = 0 → a = 0 ∧ d = 0) ∧
    b 0 = b 2 ∧ b = ![3,9*t,3] ∧ ![b 2,b 0,b 1] = ![3,3,9*t] ∧
    Orbits chosenH.seed.chart 2 := by
  obtain ⟨he,hm,⟨hi,root,uniq,_,indep,rel⟩,hb,perm,_,hr⟩ := HexagonToric.closureRank
  obtain ⟨_,_,_,_,_,_,_,_,hne,_⟩ := he.2.2
  exact ⟨hm,hi,root,uniq,indep,rel,hb,perm,orbits _ _ _ hne hr⟩

theorem pentagonVerdict :
    let s := chosenP.seed
    Intrinsic.Geometry s.chart Pentagon.covered s.hp ∧
    Orbits s.chart 3 ∧ Measured s.chart Pentagon.covered s.hp PentagonGeometry.fan 11 4 := by
  obtain ⟨he,_,_,hg,hr,hd⟩ := PentagonToric.msyVerdict
  obtain ⟨_,_,_,_,_,_,_,_,hne,_,_,geom,_⟩ := he.2.2
  exact ⟨geom,orbits _ _ _ hne hr,measured _ _ _ hg hr hd⟩

theorem hexagonVerdict :
    let s := chosenH.seed
    Intrinsic.Geometry s.chart Hexagon.covered s.hp ∧
    Orbits s.chart 2 ∧ Measured s.chart Hexagon.covered s.hp HexagonFan.fan 3 2 := by
  obtain ⟨he,_,_,hg,hr,hd⟩ := HexagonToric.msyVerdict
  obtain ⟨_,_,_,_,_,_,_,_,hne,_,_,geom,_⟩ := he.2.2
  exact ⟨geom,orbits _ _ _ hne hr,measured _ _ _ hg hr hd⟩

#print axioms orbits
#print axioms measured
#print axioms pentagonRank
#print axioms hexagonRank
#print axioms pentagonVerdict
#print axioms hexagonVerdict
end PolarVolumes.IConsumer
