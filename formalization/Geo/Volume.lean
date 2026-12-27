import Fwd.Measure

/-! Intrinsic volume on a compact link. Coordinates may have arbitrary open targets. -/
noncomputable section
namespace Geo
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Real Topology Classical Matrix
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 32768
set_option maxRecDepth 3000
namespace Vol

variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M]
    {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field} {ν : Measure M}

def chart (D : J → OpenPartialHomeomorph M Coord) (i : J) :=
  (D i).trans modelEquiv.toHomeomorph.toOpenPartialHomeomorph

def weight (G : P2Q.Field) (x : Domain) :=
  Real.sqrt (Matrix.of fun a b => G x (frame a) (frame b)).det

structure Input (D : J → OpenPartialHomeomorph M Coord) (g : J → P2Q.Field) (ν : Measure M) : Prop where
  borel_eq : (inferInstance : MeasurableSpace M) = borel M
  cover : ∀ p, ∃ i, p ∈ (D i).source
  cont : ∀ i x, x ∈ (chart D i).target → ∀ u w, ContinuousAt (fun y => g i y u w) x
  symm : ∀ i x, x ∈ (chart D i).target → ∀ u w, g i x u w = g i x w u
  pos : ∀ i x, x ∈ (chart D i).target → ∀ u, u ≠ 0 → 0 < g i x u u
  gram : ∀ i (B : Set M), MeasurableSet B → B ⊆ (D i).source →
      ∀ (F : Domain → Domain) (V : Set Domain), MeasurableSet V → InjOn F V →
        (∀ x ∈ V, ContDiffAt ℝ ∞ F x) → F '' V = modelEquiv '' (D i '' B) →
        ν B = ∫⁻ x in V, ENNReal.ofReal (Real.sqrt (Matrix.of fun a b =>
          g i (F x) (fderiv ℝ F x (frame a)) (fderiv ℝ F x (frame b))).det)

theorem ofGram (hm : ChartMetric D g) (hν : GramVolume D g ν) : Input D g ν :=
  ⟨hν.1,hm.1,fun i x _ u w => (hm.2.2.1 i u w).continuous.continuousAt,
    fun i x _ => hm.2.2.2.1 i x,fun i x _ => hm.2.2.2.2.1 i x,
    fun i B hb hs F V hv hj hd => hν.2.2 i B hb hs F V hv hj
      (fun x hx => (hd x hx).differentiableAt (by simp))⟩

omit [MeasurableSpace M] in
@[simp] theorem source (i : J) : (chart D i).source = (D i).source := by
  simp [chart]

omit [MeasurableSpace M] in
theorem image (i : J) (B : Set M) :
    chart D i '' B = modelEquiv '' (D i '' B) := by
  rw [Set.image_image]
  rfl

namespace Input
variable (h : Input D g ν)

include h in
theorem positiveWeight (i : J) {x} (hx : x ∈ (chart D i).target) : 0 < weight (g i) x := by
  apply arbitrary_density_pos
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext j k
    change star (g i x (frame k) (frame j)) = g i x (frame j) (frame k)
    rw [star_trivial,h.symm i x hx]
  intro u hu
  have hn : frame.equivFun.symm u ≠ 0 := fun q =>
    hu (frame.equivFun.symm.injective (q.trans (map_zero _).symm))
  have hw := h.pos i x hx _ hn
  rw [Module.Basis.equivFun_symm_apply] at hw
  simp only [Matrix.of_apply,dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,map_sum,
    map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum] at hw ⊢
  rw [Finset.sum_comm] at hw
  convert hw using 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

include h in
theorem continuousWeight (i : J) {x} (hx : x ∈ (chart D i).target) :
    ContinuousAt (weight (g i)) x := by
  let A := fun y => Matrix.of fun a b => g i y (frame a) (frame b)
  have ha : ContinuousAt A x := by
    exact continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b =>
      h.cont i x hx (frame a) (frame b)
  have hd : Continuous (fun B : Matrix Index Index ℝ => B.det) := continuous_id.matrix_det
  exact ((hd.continuousAt (x := A x)).comp (f := A) ha).sqrt

variable [Nonempty M]
include h in
theorem patch (i : J) {B : Set M} (hB : MeasurableSet B) (hs : B ⊆ (D i).source) :
    ν B = ∫⁻ x in chart D i '' B, Fwd.density (g i) x := by
  let _ : BorelSpace M := ⟨h.borel_eq⟩
  have hv := Fwd.measurable_image (chart D i) hB (by simpa using hs)
  have hi := h.gram i B hB hs id _ hv (injOn_id _)
    (fun _ _ => contDiffAt_id) (by rw [image_id,image])
  simpa only [Fwd.density,id_eq, fderiv_id, ContinuousLinearMap.id_apply] using hi

include h in
theorem localBounds (p : M) (A : Set M) (ha : A ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, U ⊆ A ∧ 0 < ν U ∧ ν U < ⊤ := by
  let _ : BorelSpace M := ⟨h.borel_eq⟩
  obtain ⟨i,hp⟩ := h.cover p
  let E := chart D i
  have hp' : p ∈ E.source := by simpa [E] using hp
  let a := weight (g i) (E p)
  have hpos : 0 < a := h.positiveWeight i (E.map_source hp')
  have he := E.continuousAt hp'
  have hw := (h.continuousWeight i (E.map_source hp')).comp he
  have hn : (weight (g i) ∘ E) ⁻¹' Ioo (a / 2) (a + 1) ∈ 𝓝 p :=
    hw (Ioo_mem_nhds (by change a / 2 < a; linarith) (by change a < a + 1; linarith))
  have hb : E ⁻¹' Metric.ball (E p) 1 ∈ 𝓝 p :=
    he (Metric.ball_mem_nhds _ one_pos)
  obtain ⟨U,hs,ho,hU⟩ := mem_nhds_iff.mp (inter_mem ha (inter_mem
    (E.open_source.mem_nhds hp') (inter_mem hn hb)))
  have hs' : U ⊆ E.source := fun x hx => (hs hx).2.1
  have hov := E.isOpen_image_of_subset_source ho hs'
  have hv : 0 < volume (E '' U) := hov.measure_pos volume (Nonempty.image _ ⟨p,hU⟩)
  have hf : volume (E '' U) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_) (measure_ball_lt_top (x := E p) (r := 1))
    rintro _ ⟨y,hy,rfl⟩
    exact (hs hy).2.2.2
  refine ⟨U,ho.mem_nhds hU,fun x hx => (hs hx).1,?_⟩
  rw [h.patch i ho.measurableSet (by simpa [E] using hs')]
  constructor
  · refine lt_of_lt_of_le ?_ (setLIntegral_mono' hov.measurableSet (f := fun _ => ENNReal.ofReal (a / 2)) ?_)
    · rw [setLIntegral_const]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' hv.ne'
    · rintro _ ⟨y,hy,rfl⟩
      exact ENNReal.ofReal_le_ofReal (le_of_lt (hs hy).2.2.1.1)
  · refine lt_of_le_of_lt (setLIntegral_mono' hov.measurableSet (g := fun _ => ENNReal.ofReal (a + 1)) ?_) ?_
    · rintro _ ⟨y,hy,rfl⟩
      exact ENNReal.ofReal_le_ofReal (le_of_lt (hs hy).2.2.1.2)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf

include h in
theorem finite [CompactSpace M] : IsFiniteMeasure ν := by
  let _ : IsLocallyFiniteMeasure ν := by
    refine ⟨fun p => ?_⟩
    obtain ⟨U,hU,_,_,hf⟩ := h.localBounds p univ univ_mem
    exact ⟨U,hU,hf⟩
  exact ⟨isCompact_univ.measure_lt_top⟩

include h in
theorem posOpen : ν.IsOpenPosMeasure := by
  constructor
  rintro U ho ⟨p,hp⟩
  obtain ⟨B,_,hb,hpos,_⟩ := h.localBounds p U (ho.mem_nhds hp)
  exact (lt_of_lt_of_le hpos (measure_mono hb)).ne'

variable [SecondCountableTopology M]

include h in
theorem unique {μ : Measure M} (hμ : ∀ i (B : Set M), MeasurableSet B → B ⊆ (D i).source →
    μ B = ∫⁻ x in chart D i '' B, Fwd.density (g i) x) : μ = ν := by
  let _ : BorelSpace M := ⟨h.borel_eq⟩
  ext B hb
  obtain ⟨S,hS,hd,hU,hs⟩ := Fwd.refineCharts D h.cover B hb
  rw [← hU,measure_iUnion hd hS,measure_iUnion hd hS]
  apply tsum_congr
  intro n
  obtain ⟨i,hi⟩ := hs n
  exact (hμ i _ (hS n) hi).trans (h.patch i (hS n) hi).symm

end Input

variable {N K : Type} [TopologicalSpace N] [MeasurableSpace N]
  {C : K → OpenPartialHomeomorph N Coord} {G : K → P2Q.Field} {μ : Measure N}

/-- Transition law on common chart domains for the inverse of a metric identification. -/
def Compatible (D : J → OpenPartialHomeomorph M Coord) (g : J → P2Q.Field)
    (E : OpenPartialHomeomorph M Domain) (H : P2Q.Field) : Prop :=
  ∀ i x, x ∈ E.target → E.symm x ∈ (D i).source →
    let F := Fwd.rechart D E i
    ContDiffAt ℝ ∞ F x ∧ ∀ u v, H x u v = g i (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)

variable [SecondCountableTopology M] [Nonempty M]

theorem Input.transport (h : Input D g ν) [SecondCountableTopology N] [Nonempty N]
    (h' : Input C G μ) (f : M ≃ₜ N)
    (hf : ∀ j, Compatible D g (f.transOpenPartialHomeomorph (chart C j)) (G j)) :
    Measure.map f ν = μ ∧ ν univ = μ univ := by
  let _ : BorelSpace M := ⟨h.borel_eq⟩
  let _ : BorelSpace N := ⟨h'.borel_eq⟩
  have hm := f.continuous.measurable
  have hmap : Measure.map f ν = μ := by
    apply h'.unique
    intro j B hb hs
    rw [Measure.map_apply hm hb]
    let E := f.transOpenPartialHomeomorph (chart C j)
    have hs' : f ⁻¹' B ⊆ E.source := by
      intro x hx
      change f x ∈ (chart C j).source
      rw [source]
      exact hs hx
    have eq : E '' (f ⁻¹' B) = chart C j '' B := by
      change (chart C j ∘ f) '' (f ⁻¹' B) = _
      rw [Set.image_comp,Set.image_preimage_eq _ f.surjective]
    rw [Fwd.gramTransport D g ν h.cover h.gram E (G j) (hf j) _ (hm hb) hs',eq]
  refine ⟨hmap,?_⟩
  rw [← hmap,Measure.map_apply hm MeasurableSet.univ,preimage_univ]

structure Laws (D : J → OpenPartialHomeomorph M Coord) (g : J → P2Q.Field) (ν : Measure M) : Prop where
  borel_eq : (inferInstance : MeasurableSpace M) = borel M
  patch : ∀ i (B : Set M), MeasurableSet B → B ⊆ (D i).source →
    ν B = ∫⁻ x in chart D i '' B, Fwd.density (g i) x
  reparam : ∀ (E : OpenPartialHomeomorph M Domain) (H : P2Q.Field),
    Compatible D g E H → ∀ (B : Set M), MeasurableSet B → B ⊆ E.source →
      ν B = ∫⁻ x in E '' B, Fwd.density H x
  uniq : ∀ μ : Measure M, (∀ i (B : Set M), MeasurableSet B → B ⊆ (D i).source →
    μ B = ∫⁻ x in chart D i '' B, Fwd.density (g i) x) → μ = ν
  finite : IsFiniteMeasure ν
  positive : ν.IsOpenPosMeasure
  total : 0 < ν univ ∧ ν univ < ⊤
  realMass : 0 < (ν univ).toReal ∧ ENNReal.ofReal (ν univ).toReal = ν univ
  normalized : 0 < (ν univ).toReal / π^3
  transport : ∀ {N K : Type} [TopologicalSpace N] [MeasurableSpace N]
    [SecondCountableTopology N] [Nonempty N] {C : K → OpenPartialHomeomorph N Coord}
    {G : K → P2Q.Field} {μ : Measure N}, Input C G μ → ∀ (f : M ≃ₜ N),
    (∀ j, Compatible D g (f.transOpenPartialHomeomorph (chart C j)) (G j)) →
      Measure.map f ν = μ ∧ ν univ = μ univ

end Vol

variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [SecondCountableTopology M]
  [CompactSpace M] [Nonempty M] {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M}

/-- D2. A supplied local density determines its measure, mass and transport. -/
theorem measure (h : Vol.Input D g ν) : Vol.Laws D g ν := by
  let _ : BorelSpace M := ⟨h.borel_eq⟩
  let _ := h.finite
  let _ := h.posOpen
  have hpos := isOpen_univ.measure_pos ν univ_nonempty
  have hfin := measure_lt_top ν univ
  have hr := ENNReal.toReal_pos hpos.ne' hfin.ne
  exact ⟨h.borel_eq,fun i _ hb hs => h.patch i hb hs,
    fun E H hc => Fwd.gramTransport D g ν h.cover h.gram E H hc,
    fun _ hh => h.unique hh,h.finite,h.posOpen,⟨hpos,hfin⟩,
    ⟨hr,ENNReal.ofReal_toReal hfin.ne⟩,div_pos hr (pow_pos Real.pi_pos _),
    fun hh f hf => h.transport hh f hf⟩
end Geo

#check Geo.measure
#print axioms Geo.measure
#print axioms Geo.Vol.ofGram

