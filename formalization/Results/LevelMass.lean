import Results.LevelVolume

noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ENNReal Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U)
def IsLevelVolume (ν : Measure (level c.choose)) : Prop :=
  ∀ (Q : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain) (B : Set (level c.choose)),
    MeasurableSet B → B ⊆ (chart c cov hp Q a).source →
      ν B = ∫⁻ y in e '' ((chart c cov hp Q a) '' B),
        ENNReal.ofReal (levelWeight c cov hp Q a e y)

theorem volume_local : IsLevelVolume c cov hp (levelMeasure c P) :=
  fun Q a e _ hB h => chart_volume c cov hp P Q a e hB h

theorem ext_cover {X I : Type} [MeasurableSpace X] (E : I → Set X)
    (hE : ∀ i, MeasurableSet (E i)) (μ ν : Measure X)
    (he : ∀ (i : I) (B : Set X), MeasurableSet B → B ⊆ E i → μ B = ν B)
    (T : Finset I) (B : Set X) (hB : MeasurableSet B) (h : B ⊆ ⋃ i ∈ T, E i) :
    μ B = ν B := by
  induction T using Finset.induction_on generalizing B with
  | empty =>
    have : B = ∅ := by simpa using h
    rw [this,measure_empty,measure_empty]
  | @insert i T hi ih =>
    have h' : B \ E i ⊆ ⋃ j ∈ T, E j := by
      intro x hx
      obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (h hx.1)
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact (hx.2 hx').elim
      · exact mem_iUnion₂.mpr ⟨j,hj,hx'⟩
    rw [← measure_inter_add_sdiff B (hE i) (μ:=μ),← measure_inter_add_sdiff B (hE i) (μ:=ν),
      he i _ (hB.inter (hE i)) inter_subset_right,ih _ (hB.diff (hE i)) h']

include P in
theorem unique_level_volume (fg : AddMonoid.FG (Toric.lattice v)) :
    ∃! ν, IsLevelVolume c cov hp ν := by
  have : CompactSpace (level c.choose) := isCompact_iff_compactSpace.mp
    (Section.compact_level (Section.potential_data cov c) hp fg)
  let E : Patch v × U → Set (level c.choose) := fun i : Patch v × U => (chart c cov hp i.1 i.2).source
  have ho (i) : IsOpen (E i) := (chart c cov hp i.1 i.2).open_source
  have hall : (univ : Set (level c.choose)) ⊆ ⋃ i, E i := by
    intro x _
    obtain ⟨Q,hx⟩ := cov x.val
    exact mem_iUnion.mpr ⟨(Q,(Section.readLevel Q z x).2.2),hx,mem_univ _,mem_univ _,Stereo.centered _⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover E ho hall
  refine ⟨levelMeasure c P,volume_local c cov hp P,?_⟩
  intro ν hν
  ext B hB
  apply ext_cover E (fun i => (ho i).measurableSet) ν (levelMeasure c P) _ T B hB
    ((subset_univ _).trans hT)
  exact fun i A ha hi => (hν i.1 i.2 modelEquiv A ha hi).trans
    (chart_volume c cov hp P i.1 i.2 modelEquiv ha hi).symm

theorem angles_finite : volume angles ≠ ⊤ := by
  intro h
  have eq := angle_volume
  rw [h,ENNReal.toReal_top] at eq
  exact (show 0 < (2*π)^3 by positivity).ne eq

variable [Nonempty ι] (F : Fan ι)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    (hz : z ∈ interior F.body)

include hv hz in
theorem levelMeasure_mass :
    IsFiniteMeasure (levelMeasure c P) ∧
    ((levelMeasure c P) univ).toReal = area S P c.choose ∧
    ((levelMeasure c P) univ).toReal / π^3 = 2 * F.polarArea z / 27 := by
  obtain ⟨hi,_⟩ := S.transfer (Transverse.convex F v hv z) (Transverse.compact F v hv z hz)
    (fun _ => (1:ℝ)) continuous_const
  simp only [mul_one] at hi
  have hj : Integrable (fun _ : Space => (1:ℝ)) (volume.restrict angles) :=
    integrableOn_const angles_finite
  have hk : Integrable (fun x : Domain => Real.exp (-S.ψ x.1)/12) (volume.restrict box) := by
    rw [box,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ]
    simpa only [mul_one] using (hi.div_const 12).mul_prod hj
  have hp' (x : Domain) : 0 ≤ Real.exp (-S.ψ x.1)/12 := by positivity
  have eq : levelMeasure c P univ = ENNReal.ofReal
      (∫ x in box, Real.exp (-S.ψ x.1)/12) := by
    rw [levelMeasure_apply c P MeasurableSet.univ,preimage_univ,univ_inter,
      ofReal_integral_eq_lintegral_ofReal hk (Eventually.of_forall hp')]
  have hm : ((levelMeasure c P) univ).toReal = area S P c.choose := by
    rw [eq,ENNReal.toReal_ofReal (integral_nonneg hp')]
    have h₁ := c.choose_spec.2.2.2.2.1
    have h₂ := fun y hy => (c.choose_spec.2.2.2.2.2 P y hy).1
    unfold area
    rw [← area_eq S z P h₁ h₂]
    simp only [weight_formula S z P h₁ h₂,box]
  exact ⟨⟨by rw [eq]; exact ENNReal.ofReal_lt_top⟩,hm,by rw [hm]; exact (regular F hv hz S P c).2⟩

#print axioms unique_level_volume
#print axioms levelMeasure_mass
end PolarVolumes.Analytic.LinkIntegral