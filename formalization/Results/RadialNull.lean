import Results.RadialSmoothLink
import Results.RadialMeasure

noncomputable section
namespace PolarVolumes.Analytic.Section
open Set Moment Toric Area Comparison Transfer
open PentagonToric (Vec)
open Patch (radial)
open Reduction.Patch (Coord U)
open scoped Classical ContDiff Topology Manifold

variable {ι : Type} [Fintype ι] {v : ι → Vec} {b : Plane} {Φ : target v → ℝ}
    (d : Data b Φ) (hp : ReebSlice.positive v (direction b))
    (hs : ∀ P : Patch v, ∀ z ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) z)
    (cov : Patch.Covering v)

open MeasureTheory

def omitted (Φ : target v → ℝ) : Set (level Φ) :=
  {x | x.val ∉ regularOrbit v}

def axes : Set Coord :=
  ({0} ×ˢ univ) ∪ (univ ×ˢ ({0} ×ˢ univ))

theorem axes_null : volume axes = 0 := by
  apply measure_union_null
  · rw [Measure.volume_eq_prod,Measure.prod_prod]
    simp
  · rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod]
    simp

theorem omitted_axes (P : Patch v) (a : U) :
    (localChart P d hp a) '' ((localChart P d hp a).source ∩ omitted Φ) ⊆ axes := by
  rintro _ ⟨x,⟨hx,he⟩,rfl⟩
  have hy : adjust P b x.val ∈ P.source := (adjust_source P b x.val).mpr hx.1
  let z := P.read (adjust P b x.val)
  have hn : z 2 ≠ 0 := hy
  change z 0 = 0 ∧ _ ∨ _ ∧ z 1 = 0 ∧ _
  by_cases h₀ : z 0 = 0
  · exact Or.inl ⟨h₀,mem_univ _⟩
  by_cases h₁ : z 1 = 0
  · exact Or.inr ⟨mem_univ _,h₁,mem_univ _⟩
  exfalso
  apply he
  intro m hm
  have hh : (adjust P b x.val).val m = 0 := by
    rw [adjust,radial_character,hm,mul_zero]
  have hw := P.write_val (P.read (adjust P b x.val)) hy
  rw [P.write_read _ hy] at hw
  rw [hw] at hh
  unfold Patch.monomial coeff at hh
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ h₁))
    (zpow_ne_zero _ hn) hh

theorem omitted_chart_null (P : Patch v) (a : U) :
    volume ((localChart P d hp a) '' ((localChart P d hp a).source ∩ omitted Φ)) = 0 :=
  measure_mono_null (omitted_axes d hp P a) axes_null

def ChartDensity (ν : Measure (level Φ)) : Prop :=
  ∀ (P : Patch v) (a : U), ∀ B ⊆ (localChart P d hp a).source,
    volume ((localChart P d hp a) '' B) = 0 → ν B = 0

include cov in
theorem omitted_level_null (fg : AddMonoid.FG (lattice v))
    (ν : Measure (level Φ)) (hd : ChartDensity d hp ν) : ν (omitted Φ) = 0 := by
  have : CompactSpace (level Φ) := isCompact_iff_compactSpace.mp (compact_level d hp fg)
  let E := fun c : Patch v × U => (localChart c.1 d hp c.2).source
  have ho (c) : IsOpen (E c) := (localChart c.1 d hp c.2).open_source
  have hall : (univ : Set (level Φ)) ⊆ ⋃ c, E c := by
    intro x _
    obtain ⟨P,hx⟩ := cov x.val
    exact mem_iUnion.mpr ⟨(P,(readLevel P b x).2.2),hx,mem_univ _,mem_univ _,Stereo.centered _⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover E ho hall
  have hsub : omitted Φ ⊆ ⋃ c ∈ T, E c ∩ omitted Φ := by
    intro x hx
    obtain ⟨c,hc,hx'⟩ := mem_iUnion₂.mp (hT (mem_univ x))
    exact mem_iUnion₂.mpr ⟨c,hc,hx',hx⟩
  apply measure_mono_null hsub
  apply measure_biUnion_null_iff T.countable_toSet |>.mpr
  exact fun c _ => hd c.1 c.2 _ inter_subset_left (omitted_chart_null d hp c.1 c.2)

end PolarVolumes.Analytic.Section

#print axioms PolarVolumes.Analytic.Section.omitted_level_null
