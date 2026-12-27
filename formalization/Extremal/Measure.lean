import Extremal.MeasurePatch
noncomputable section
namespace Extremal.Mass
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter Module Geo Geo.Transport Geo.Forward
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold Matrix
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 3500
open P2B P3A

variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)


theorem local_mass (W : Finset (Z 3)) :
    let _ := h.action
    let _ := h.coneAction
    Geometry (h.μ d) b W →
      ∀ y ∈ openPart W, ∃ O : Set (E 3), IsOpen O ∧ y ∈ O ∧
      ∀ S : Set (E 3), MeasurableSet S → S ⊆ O →
      cm ν ((coords ∘ h.μ d) ⁻¹' S) = ENNReal.ofReal ((2*π)^3) * volume S := by
  let _ := h.action
  let _ := h.coneAction
  let _ := h.charts (ContinuousLinearEquiv.refl ℝ U)
  let _ := h.count
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  dsimp only
  intro H y hy
  obtain ⟨O,ho,hy,σ,props⟩ := local_section h d W H y hy
  refine ⟨O,ho,hy,fun S hS hs => ?_⟩
  let V := sep '' (S ×ˢ box)
  have hv : MeasurableSet V := sep.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
    (hS.prod measurable_box)
  have he (z) (hz : z ∈ V) : pos z ∈ O := by
    obtain ⟨p,hp,rfl⟩ := hz
    rw [pos_sep]
    exact hs hp.1
  have sm := fun z hz => (props z hz).1
  have val := fun z hz => (props z hz).2.1
  have bij := param_bij σ val H.inv H.out.fiber (fun z hz => (props z hz).2.2) S hs
  let q := h.canonical d (ContinuousLinearEquiv.refl ℝ U)
  have hc : ContinuousOn (param σ) V := fun z hz =>
    (param_smooth q.joint σ sm z (he z hz)).continuousAt.continuousWithinAt
  have hj := jacobian h d O ho σ val H.inv sm
  rw [chart_change h _ V ((coordinates_cont.comp H.cont).measurable hS) hv _ bij hc
    (fun i z hz => hj i z (he z hz)),← preserving.measure_preimage hv.nullMeasurableSet]
  rw [show sep ⁻¹' V = S ×ˢ box from sep.injective.preimage_image _,
    Measure.volume_eq_prod (E 3) (E 3),Measure.prod_prod,box_vol,mul_comm]

end Extremal.Mass
namespace Extremal
open Mass P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter Module Geo Geo.Transport Geo.Forward
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Manifold Matrix
open P2B P3A
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)


theorem pushforward (W : Finset (Z 3)) :
    let _ := h.action
    let _ := h.coneAction
    Geometry (h.μ d) b W →
    Measure.map (Geo.coords ∘ h.μ d)
        (((volume : Measure ℝ).withDensity (fun s => ENNReal.ofReal (Real.exp (6*s)))).prod ν) =
      ENNReal.ofReal ((2*Real.pi)^3) •
        (volume : Measure (P3A.E 3)).restrict (Geo.coords '' {v | Geo.positive W v}) := by
  let _ := h.action
  let _ := h.coneAction
  let _ := h.count
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  dsimp only
  intro H
  have hm := (coordinates_cont.comp H.cont).measurable
  let f := coords ∘ h.μ d
  have hfull : ∀ᵐ x ∂cm ν, f x ∈ openPart W := by
    filter_upwards [ae_strict h d W H] with x hx
    refine ⟨h.μ d x,⟨hx,?_⟩,rfl⟩
    intro hx0
    have hp := H.reeb x
    rw [show h.μ d x = 0 from hx0] at hp
    exact (half_pos (pow_pos (H.out.radial.pos x) 2)).ne hp
  have ha := openPart_ae W (fun n hn => ((H.out.link.labels n).mp hn).1.1)
  change openPart W =ᵐ[volume] (coords '' {v | positive W v}) at ha
  ext B hB
  rw [Measure.map_apply hm hB,smul_apply,smul_eq_mul,
    ← Measure.restrict_congr_set ha, Measure.restrict_apply hB]
  change cm ν (f ⁻¹' B) = _
  have eq : f ⁻¹' B =ᵐ[cm ν] f ⁻¹' (B ∩ openPart W) := by
    filter_upwards [hfull] with x hx
    exact (show f x ∈ B ↔ f x ∈ B ∩ openPart W from ⟨fun hb => ⟨hb,hx⟩,fun hb => hb.1⟩)
  rw [measure_congr eq]
  let X := B ∩ openPart W
  have mx := hB.inter (openPart_open W).measurableSet
  rcases X.eq_empty_or_nonempty with ex|ne
  · simp [show B ∩ openPart W = ∅ from ex]
  choose O op mem prop using fun y : openPart W => local_mass h d W H y y.prop
  obtain ⟨S,hS,hd,hU,hs⟩ := refineOpen O op X mx ne (fun y hy => ⟨⟨y,hy.2⟩,mem _⟩)
  change cm ν (f ⁻¹' X) = _ * volume X
  have dis : Pairwise (fun i j => Disjoint (f ⁻¹' S i) (f ⁻¹' S j)) :=
    fun _ _ he => (hd he).preimage f
  rw [← hU,preimage_iUnion,measure_iUnion dis (fun i => hm (hS i)),
    measure_iUnion hd hS,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  obtain ⟨j,hj⟩ := hs i
  exact prop j (S i) (hS i) hj

end Extremal
#print axioms Extremal.pushforward
