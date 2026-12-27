import Extremal.MeasureFixed
import Geo.Results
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

section
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [Nonempty M]

omit [Nonempty M] in
theorem refineOpen (U : J → Set M) (ho : ∀ j, IsOpen (U j))
    (B : Set M) (hB : MeasurableSet B) (hb : B.Nonempty)
    (cover : ∀ x ∈ B, ∃ j, x ∈ U j) :
    ∃ S : ℕ → Set M, (∀ n, MeasurableSet (S n)) ∧
      Pairwise (fun n m => Disjoint (S n) (S m)) ∧ (⋃ n, S n) = B ∧
      (∀ n, ∃ i, S n ⊆ U i) := by
  classical
  obtain ⟨r,hr,hu⟩ := (HereditarilyLindelofSpace.isLindelof B).elim_countable_subcover
    (fun i => U i) (fun i => ho i)
    (fun x hx => mem_iUnion.mpr (cover x hx))
  have he : r.Nonempty := by
    obtain ⟨x,hx⟩ := hb
    obtain ⟨j,hj,_⟩ := mem_iUnion₂.mp (hu hx)
    exact ⟨j,hj⟩
  obtain ⟨j,rfl⟩ := hr.exists_eq_range he
  let T := fun n => B ∩ U (j n)
  refine ⟨disjointed T, MeasurableSet.disjointed
    (fun n => hB.inter (ho (j n)).measurableSet),
    disjoint_disjointed T, ?_, fun n => ⟨j n,(disjointed_subset T n).trans inter_subset_right⟩⟩
  rw [iUnion_disjointed]
  refine Subset.antisymm (iUnion_subset (fun _ => inter_subset_left)) (fun x hx => ?_)
  obtain ⟨i,⟨n,rfl⟩,hi⟩ := mem_iUnion₂.mp (hu hx)
  exact mem_iUnion.mpr ⟨n,hx,hi⟩

omit [SecondCountableTopology M] in
theorem measurable_image {V : Type} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] (E : OpenPartialHomeomorph M V) {B : Set M}
    (h : MeasurableSet B) (hs : B ⊆ E.source) : MeasurableSet (E '' B) := by
  have eq : E '' B = E.target ∩ E.symm ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨E.map_source (hs hy), by simpa [E.left_inv (hs hy)]⟩
    · rintro ⟨hx,hb⟩
      exact ⟨E.symm x,hb,E.right_inv hx⟩
  classical
  obtain ⟨p⟩ := ‹Nonempty M›
  let H := E.target.piecewise E.symm (fun _ => p)
  have mh : Measurable H := E.symm.continuousOn.measurable_piecewise
    continuousOn_const E.open_target.measurableSet
  have e : E '' B = E.target ∩ H ⁻¹' B := by
    rw [eq]
    ext x
    by_cases hx : x ∈ E.target <;> simp [H,hx]

  rw [e]
  exact E.open_target.measurableSet.inter (mh h)
end

abbrev U := ℝ × Domain
def cm {M : Type} [MeasurableSpace M] (ν : Measure M) :=
  ((volume : Measure ℝ).withDensity (fun s => ENNReal.ofReal (Real.exp (6*s)))).prod ν
def cden (G : P2Q.Field) (z : U) := ENNReal.ofReal (z.1^5) * Fwd.density G z.2

variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)

include h in
theorem radial (i : J) {B : Set (ℝ × M)} (hB : MeasurableSet B) (hs : B ⊆ (A D i).source) :
    cm ν B = ∫⁻ z in (A D i) '' B, cden (g i) z := by
  let _ := h.inhabited
  let _ := h.compact
  let _ := h.count
  let _ := h.volume.finite
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  let X := (A D i) '' B
  have hX : MeasurableSet X := measurable_image _ hB hs
  have hw : Measurable (cden (g i)) := by
    have hg : Continuous (fun y => Matrix.of fun j l => g i y (frame j) (frame l)) :=
      continuous_pi fun j => continuous_pi fun l => (h.metric.2.2.1 _ _ _).continuous
    exact ((continuous_fst.pow 5).measurable.ennreal_ofReal).mul
      ((hg.matrix_det.sqrt.comp continuous_snd).measurable.ennreal_ofReal)
  have hr : X ⊆ (Real.exp '' univ) ×ˢ (univ : Set Domain) := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨⟨x.1,trivial,rfl⟩,trivial⟩
  have hh : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (6*s))) := by fun_prop
  rw [cm,Measure.prod_apply hB,lintegral_withDensity_eq_lintegral_mul _ hh
    (measurable_measure_prodMk_left hB),Measure.volume_eq_prod,
    ← lintegral_indicator hX, lintegral_prod _ (hw.indicator hX).aemeasurable]
  let F := fun r : ℝ => ∫⁻ z : Domain, X.indicator (cden (g i)) (r,z)
  have eq : ∫⁻ r, F r = ∫⁻ r in Real.exp '' univ, F r := by
    rw [← lintegral_indicator (by rw [image_univ,Real.range_exp]; exact measurableSet_Ioi)]
    apply lintegral_congr
    intro r
    by_cases he : r ∈ Real.exp '' univ
    · rw [indicator_of_mem he]
    rw [indicator_of_notMem he]
    have no (x : Domain) : (r,x) ∉ X := fun hx => he (hr hx).1
    simp only [F,indicator_of_notMem (no _),lintegral_zero]
  rw [eq,lintegral_image_eq_lintegral_abs_deriv_mul (f':=Real.exp) MeasurableSet.univ
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    Measure.restrict_univ]
  apply lintegral_congr
  intro s
  let B' := Prod.mk s ⁻¹' B
  have hb' : MeasurableSet B' := measurable_prodMk_left hB
  have hs' : B' ⊆ (D i).source := by
    rw [← Vol.source]
    exact fun x hx => (hs (show (s,x) ∈ B from hx)).2
  have ex : F (Real.exp s) =
      ENNReal.ofReal (Real.exp s ^ 5) * ν B' := by
    rw [h.volume.patch i hb' hs',← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator (Fwd.measurable_image _ hb' (by simpa using hs'))]
    apply lintegral_congr
    intro x
    have ex' : (Real.exp s,x) ∈ X ↔ x ∈ Vol.chart D i '' B' := by
      constructor
      · rintro ⟨⟨r,p⟩,hp,he⟩
        have er : r = s := Real.exp_injective (congrArg Prod.fst he)
        subst r
        exact ⟨p,hp,congrArg Prod.snd he⟩
      rintro ⟨p,hp,rfl⟩
      exact ⟨(s,p),hp,rfl⟩
    by_cases hx : x ∈ Vol.chart D i '' B'
    · rw [indicator_of_mem (ex'.mpr hx),indicator_of_mem hx]; rfl
    rw [indicator_of_notMem (mt ex'.mp hx),indicator_of_notMem hx]
  rw [ex,abs_of_pos (Real.exp_pos s),← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos s).le,
      ← pow_succ',← Real.exp_nat_mul]
  norm_num [B']

include h d in
theorem fixed_cm (n : Z 3) (hn : Primitive n) :
    let _ := h.coneAction
    cm ν {x : ℝ × M | wind n π • x = x} = 0 := by
  let _ := h.inhabited
  let _ := h.connected
  let _ := h.t2
  let _ := h.count
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  let _ := h.coneAction
  let _ := h.coneContinuous
  let _ := h.coneFaithful
  let L := ContinuousLinearEquiv.refl ℝ U
  let _ := h.charts L
  let _ := h.smoothAtlas L
  let q := h.canonical d L
  let B := {x : ℝ × M | wind n π • x = x}
  change cm ν B = 0
  rcases B.eq_empty_or_nonempty with eq|ne
  · rw [eq,measure_empty]
  have hb : MeasurableSet B := (isClosed_eq ((continuous_const (y:=wind n π)).smul continuous_id) continuous_id).measurableSet
  obtain ⟨S,hS,hd,hU,hs⟩ := refineOpen (fun i => (A D i).source)
    (fun i => (A D i).open_source) B hb ne (fun x _ => ⟨_,h.idx_cone x⟩)
  rw [← hU]
  apply measure_iUnion_null
  intro j
  obtain ⟨i,hi⟩ := hs j
  rw [radial h i (hS j) hi]
  have sub : S j ⊆ B := by rw [← hU]; exact subset_iUnion S j
  have hz : volume (A D i '' S j) = 0 := fixed_null (q.w i) q.joint (volume.prod (volume.prod volume))
    (involution hn).1 (involution hn).2 hi (fun x hx => sub hx)
  rw [Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure]

theorem ae_strict (W : Finset (Z 3)) :
    let _ := h.action
    let _ := h.coneAction
    Geometry (h.μ d) b W → ∀ᵐ x ∂cm ν, h.μ d x ∈ strict W := by
  let _ := h.action
  let _ := h.coneAction
  dsimp only
  intro H
  have aef : ∀ᵐ x ∂cm ν, ∀ n ∈ W, wind n π • x ≠ x := by
    have f : ∀ᵐ x ∂cm ν, ∀ n : W, wind n.val π • x ≠ x := by
      rw [ae_all_iff]
      intro n
      simpa only [ae_iff,not_not] using fixed_cm h d n ((H.out.link.labels _).mp n.prop).1.1
    exact f.mono fun x hx n hn => hx ⟨n,hn⟩
  filter_upwards [aef] with x hx
  intro n hn
  have hp : positive W (h.μ d x) := by
    change h.μ d x ∈ {v | positive W v}
    rw [← H.out.image]
    exact mem_insert_of_mem _ (mem_range_self x)
  refine lt_of_le_of_ne (hp n hn) (fun he => hx n hn ?_)
  have hz : ((h.μ d) ∘ inclusion) x.2 (ivec n) = 0 := by
    rw [H.out.radial.hom x,smul_apply,smul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (H.out.radial.pos x).ne')
  exact Prod.ext rfl (Geo.Singular.wind_fixed H.out.link hn x.2 hz π)
end Extremal.Mass
