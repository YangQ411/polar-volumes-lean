import QLevel

/-! Volume in arbitrary compatible coordinates by countable Borel refinement. -/
noncomputable section
namespace Fwd
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 32768
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M]
  [BorelSpace M] [SecondCountableTopology M] [Nonempty M]

theorem refineCharts (D : J → OpenPartialHomeomorph M Coord)
    (cover : ∀ x, ∃ j, x ∈ (D j).source) (B : Set M) (hB : MeasurableSet B) :
    ∃ S : ℕ → Set M, (∀ n, MeasurableSet (S n)) ∧
      Pairwise (fun n m => Disjoint (S n) (S m)) ∧ (⋃ n, S n) = B ∧
      (∀ n, ∃ i, S n ⊆ (D i).source) := by
  classical
  obtain ⟨r,hr,hu⟩ := isLindelof_univ.elim_countable_subcover
    (fun i => (D i).source) (fun i => (D i).open_source)
    (fun x _ => mem_iUnion.mpr (cover x))
  have he : r.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨j,hj,_⟩ := mem_iUnion₂.mp (hu (mem_univ x))
    exact ⟨j,hj⟩
  obtain ⟨j,rfl⟩ := hr.exists_eq_range he
  let T := fun n => B ∩ (D (j n)).source
  refine ⟨disjointed T, MeasurableSet.disjointed
    (fun n => hB.inter (D (j n)).open_source.measurableSet),
    disjoint_disjointed T, ?_, fun n => ⟨j n,(disjointed_subset T n).trans inter_subset_right⟩⟩
  rw [iUnion_disjointed]
  refine Subset.antisymm (iUnion_subset (fun _ => inter_subset_left)) (fun x hx => ?_)
  obtain ⟨i,⟨n,rfl⟩,hi⟩ := mem_iUnion₂.mp (hu (mem_univ x))
  exact mem_iUnion.mpr ⟨n,hx,hi⟩

omit [SecondCountableTopology M] in
theorem measurable_image (E : OpenPartialHomeomorph M Domain) {B : Set M}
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

def density (G : P2Q.Field) (x : Domain) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (Matrix.of fun a b => G x (frame a) (frame b)).det)

def rechart (D : J → OpenPartialHomeomorph M Coord)
    (E : OpenPartialHomeomorph M Domain) (i : J) (x : Domain) :=
  modelEquiv (D i (E.symm x))

/-- Historical differentiable reparametrization version. -/
theorem gramTransportDiff (D : J → OpenPartialHomeomorph M Coord)
    (g : J → P2Q.Field) (ν : Measure M) (hm : ChartMetric D g) (hν : GramVolume D g ν)
    (E : OpenPartialHomeomorph M Domain) (G : P2Q.Field)
    (hc : ∀ i x, x ∈ E.target → E.symm x ∈ (D i).source →
      let F := rechart D E i
      DifferentiableAt ℝ F x ∧ ∀ u v, G x u v = g i (F x) (fderiv ℝ F x u) (fderiv ℝ F x v))
    (B : Set M) (hb : MeasurableSet B) (hs : B ⊆ E.source) :
    ν B = ∫⁻ x in E '' B, density G x := by
  classical
  obtain ⟨S,hS,hd,hU,hsub⟩ := refineCharts D hm.1 B hb
  have hE (i) : S i ⊆ E.source := fun x hx =>
    hs (hU ▸ mem_iUnion.mpr ⟨i,hx⟩ : x ∈ B)
  have hD : Pairwise (fun i j => Disjoint (E '' S i) (E '' S j)) := by
    intro i j hij
    rw [disjoint_iff_inter_eq_empty, ← E.injOn.image_inter (hE i) (hE j),
      disjoint_iff_inter_eq_empty.mp (hd hij),image_empty]
  rw [← hU, measure_iUnion hd hS, image_iUnion,
    lintegral_iUnion (fun i => measurable_image E (hS i) (hE i)) hD]
  apply tsum_congr
  intro n
  obtain ⟨i,hi⟩ := hsub n
  let F := rechart D E i
  have he (x) (hx : x ∈ E '' S n) : x ∈ E.target ∧ E.symm x ∈ S n := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨E.map_source (hE n hy),by rwa [E.left_inv (hE n hy)]⟩
  have hin : InjOn F (E '' S n) := by
    intro x hx y hy eq
    exact E.symm.injOn (he x hx).1 (he y hy).1
      ((D i).injOn (hi (he x hx).2) (hi (he y hy).2) (modelEquiv.injective eq))
  have img : F '' (E '' S n) = modelEquiv '' (D i '' S n) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_, ⟨_,(he y hy).2,rfl⟩,rfl⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨_,hy,rfl⟩,by simp [F,rechart,E.left_inv (hE n hy)]⟩
  rw [hν.2.2 i _ (hS n) hi F _ (measurable_image E (hS n) (hE n)) hin
      (fun x hx => (hc i x (he x hx).1 (hi (he x hx).2)).1) img]
  apply setLIntegral_congr_fun (measurable_image E (hS n) (hE n))
  intro x hx
  simp only [density, (hc i x (he x hx).1 (hi (he x hx).2)).2,F]

#check gramTransportDiff
#print axioms gramTransportDiff

/-- General smooth version. The covering chart targets may be proper open subsets.
    Only smooth reparametrizations with image in one chart are required. -/
theorem gramTransport (D : J → OpenPartialHomeomorph M Coord)
    (g : J → P2Q.Field) (ν : Measure M) (hm : ∀ x, ∃ i, x ∈ (D i).source)
    (hν : ∀ i (B : Set M), MeasurableSet B → B ⊆ (D i).source →
      ∀ (F : Domain → Domain) (V : Set Domain), MeasurableSet V → InjOn F V →
        (∀ x ∈ V, ContDiffAt ℝ ∞ F x) → F '' V = modelEquiv '' (D i '' B) →
        ν B = ∫⁻ x in V, ENNReal.ofReal (Real.sqrt (Matrix.of fun a b =>
          g i (F x) (fderiv ℝ F x (frame a)) (fderiv ℝ F x (frame b))).det))
    (E : OpenPartialHomeomorph M Domain) (G : P2Q.Field)
    (hc : ∀ i x, x ∈ E.target → E.symm x ∈ (D i).source →
      let F := rechart D E i
      ContDiffAt ℝ ∞ F x ∧ ∀ u v, G x u v = g i (F x) (fderiv ℝ F x u) (fderiv ℝ F x v))
    (B : Set M) (hb : MeasurableSet B) (hs : B ⊆ E.source) :
    ν B = ∫⁻ x in E '' B, density G x := by
  classical
  obtain ⟨S,hS,hd,hU,hsub⟩ := refineCharts D hm B hb
  have hE (i) : S i ⊆ E.source := fun x hx =>
    hs (hU ▸ mem_iUnion.mpr ⟨i,hx⟩ : x ∈ B)
  have hD : Pairwise (fun i j => Disjoint (E '' S i) (E '' S j)) := by
    intro i j hij
    rw [disjoint_iff_inter_eq_empty, ← E.injOn.image_inter (hE i) (hE j),
      disjoint_iff_inter_eq_empty.mp (hd hij),image_empty]
  rw [← hU, measure_iUnion hd hS, image_iUnion,
    lintegral_iUnion (fun i => measurable_image E (hS i) (hE i)) hD]
  apply tsum_congr
  intro n
  obtain ⟨i,hi⟩ := hsub n
  let F := rechart D E i
  have he (x) (hx : x ∈ E '' S n) : x ∈ E.target ∧ E.symm x ∈ S n := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨E.map_source (hE n hy),by rwa [E.left_inv (hE n hy)]⟩
  have hin : InjOn F (E '' S n) := by
    intro x hx y hy eq
    exact E.symm.injOn (he x hx).1 (he y hy).1
      ((D i).injOn (hi (he x hx).2) (hi (he y hy).2) (modelEquiv.injective eq))
  have img : F '' (E '' S n) = modelEquiv '' (D i '' S n) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_, ⟨_,(he y hy).2,rfl⟩,rfl⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨_,hy,rfl⟩,by simp [F,rechart,E.left_inv (hE n hy)]⟩
  rw [hν i _ (hS n) hi F _ (measurable_image E (hS n) (hE n)) hin
      (fun x hx => (hc i x (he x hx).1 (hi (he x hx).2)).1) img]
  apply setLIntegral_congr_fun (measurable_image E (hS n) (hE n))
  intro x hx
  simp only [density, (hc i x (he x hx).1 (hi (he x hx).2)).2,F]

#check gramTransport
#print axioms gramTransport
end Fwd
