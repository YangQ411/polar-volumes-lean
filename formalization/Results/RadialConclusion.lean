import Results.RadialEmbedding
import Results.RadialNull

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

open Patch Transverse MeasureTheory

def SmoothLevel (d : Data b Φ) (hp : ReebSlice.positive v (direction b))
    (cov : Covering v) : Prop :=
  letI := levelSpace d hp cov
  letI := analyticSpace cov
  let i : level Φ → target v := Subtype.val
  IsCompact (level Φ) ∧
  IsManifold 𝓘(ℝ,Coord) ∞ (level Φ) ∧
  Module.finrank ℝ Coord = 5 ∧
  IsManifold 𝓘(ℝ,W) ∞ (target v) ∧
  Topology.IsEmbedding i ∧
  ContMDiff 𝓘(ℝ,Coord) 𝓘(ℝ,W) ∞ i ∧
  ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,Coord) ∞ (project d) ∧
  (∀ x : level Φ, Function.Injective (mfderiv 𝓘(ℝ,Coord) 𝓘(ℝ,W) i x)) ∧
  ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,ℝ) ∞ (time Φ) ∧
  (∀ x : target v, Function.Surjective (mfderiv 𝓘(ℝ,W) 𝓘(ℝ,ℝ) (time Φ) x)) ∧
  (∀ ν : Measure (level Φ), ChartDensity d hp ν → ν (omitted Φ) = 0) ∧
  ∃ E : Diffeomorph (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Coord)) 𝓘(ℝ,W) (ℝ × level Φ) (target v) ∞,
    (∀ s l, E (s,l) = radial b s l.val) ∧
    ∀ y, E.symm y = (time Φ y,project d y)

include hs in
theorem smooth_level (fg : AddMonoid.FG (lattice v)) : SmoothLevel d hp cov := by
  obtain ⟨he,hi,hp',hi'⟩ := embedded d hp hs cov
  obtain ⟨ht,ht'⟩ := submersion d hp hs cov
  exact ⟨compact_level d hp fg,manifold d hp cov,Reduction.Patch.dim_coord,target_manifold cov,
    he,hi,hp',hi',ht,ht',omitted_level_null d hp cov fg,smooth_product d hp hs cov⟩

theorem from_chart (fg : AddMonoid.FG (lattice v))
    {S : Solution (interior (body v b))} (h : ChartConclusion v b S) :
    SmoothLevel (potential_data cov h) hp cov :=
  smooth_level _ hp (fun P z hz => (h.choose_spec.2.2.2.2.2 P z hz).1) cov fg

theorem pentagon_smooth (hb : b ∈ interior PentagonGeometry.fan.body)
    (D : Label.Data PentagonToric.ray PentagonGeometry.fan b) :
    SmoothLevel (potential_data Pentagon.covered (pentagon_chart hb D).1)
      ((ReebSlice.positive_iff _ _ GoodCone.Pentagon.dual_eq _).mpr hb) Pentagon.covered :=
  from_chart _ _ pentagon_fg.1 _

theorem hexagon_smooth (hb : b ∈ interior HexagonFan.fan.body)
    (D : Label.Data HexagonToric.ray HexagonFan.fan b) :
    SmoothLevel (potential_data Hexagon.covered (hexagon_chart hb D).1)
      ((ReebSlice.positive_iff _ _ GoodCone.Hexagon.dual_eq _).mpr hb) Hexagon.covered :=
  from_chart _ _ hexagon_fg.1 _

end PolarVolumes.Analytic.Section

#print axioms PolarVolumes.Analytic.Section.pentagon_smooth
#print axioms PolarVolumes.Analytic.Section.hexagon_smooth
