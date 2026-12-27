import Geo.Transition
import Geo.GlobalQuotient
import Geo.GlobalClassification
noncomputable section
open P3A P2B P3 Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
variable {d : Base X V} {b : E 3} {M : X → P6.Dual} {r : X → ℝ} {e : OpenPartialHomeomorph X V}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
variable {Y E' A : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace A]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {i : Y → X} {pr : X → Y} {y : Y} {W : Finset (Z 3)}

variable [T2Space Y] [ContinuousSMul T Y] [CompactSpace Y] [ConnectedSpace Y]
  [ContinuousSMul T X]

theorem globalMoment (l : Level i M b) (a : Radial (M ∘ i) M r l.pr)
    (ho : IsOpenMap (fun x => ((⟨r x,a.pos x⟩ : Ioi (0:ℝ)),l.pr x)))
    (h : LabeledGerms (M ∘ i) b) :
    Global (M ∘ i) ∧ (∀ x, M ⁻¹' {M x} = range (fun g : T => g • x)) ∧
    (∀ v ∈ range M, IsConnected (M ⁻¹' {v})) ∧
    IsOpenMap (toImage M) ∧
    ∃ e : MulAction.orbitRel.Quotient T X ≃ₜ ↥(range M),
      ∀ x, e (Quotient.mk (MulAction.orbitRel T X) x) = toImage M x := by
  obtain ⟨W,p⟩ := labeledModel (l.cont.comp l.hi) l.unit h
  obtain ⟨_,_,hf,hc⟩ := p.link.cone b l.unit M r l.pr a.pos a.sep a.fixed a.compat a.hom
  exact ⟨p.link,hf,hc,(a.imageProduct p.link l.unit l.cont ho).1,
    a.quotient p.link l.unit l.cont ho⟩

theorem cone (l : Level i M b) (a : Radial (M ∘ i) M r l.pr)
    (h : LabeledGerms (M ∘ i) b) :
    ∃ W, Stratified (M ∘ i) b W ∧ insert 0 (range M) = {v | positive W v} ∧
      (∀ v ∈ insert (0:P6.Dual) (range M), v b = 1/2 ↔ v ∈ range (M ∘ i)) := by
  obtain ⟨W,p⟩ := labeledModel (l.cont.comp l.hi) l.unit h
  have he := (hull_eq_insert M r l.pr a.onto a.hom).symm.trans p.cone
  refine ⟨W,p,he,?_⟩
  rw [he]
  exact fun v hv => ⟨fun h' => p.normalized.symm ▸ (show v ∈ slice b W from ⟨h',hv⟩),
    by rintro ⟨x,rfl⟩;exact l.unit x⟩

variable {f : Y → P6.Dual}
theorem facets (p : Stratified f b W) :
    BijOn (face (hull (range f))) (↑W) (coneFacets (hull (range f))) ∧
    BijOn (face (range f)) (↑W) (facetSets (range f)) ∧
    (∀ n ∈ W, ∃ x ∈ (range f).extremePoints ℝ, ∃ y ∈ (range f).extremePoints ℝ,
      x ≠ y ∧ face (range f) n = segment ℝ x y ∧
      face (range f) n ∩ (range f).extremePoints ℝ = {x,y}) ∧
    (∀ n ∈ W, ∀ m ∈ W, Adjacent (range f) n m →
       BasisPair n m ∧ ∃ v ∈ (range f).extremePoints ℝ,
         face (range f) n ∩ face (range f) m = {v} ∧ actives W v = {n,m} ∧
         ∀ x, f x = v → WindPair (MulAction.stabilizer T x) n m) ∧
    (∀ v ∈ range f, v ∈ (range f).extremePoints ℝ ↔ (actives W v).card = 2) ∧
    (∀ n ∈ W, ∀ v ∈ range f, v ∈ openSide (range f) n ↔ actives W v = {n}) ∧
    (∀ F, IsExtreme ℝ (hull (range f)) F → Convex ℝ F → (∃ v ∈ F, v ≠ 0) →
       F = hull (range f) ∨ (∃ n ∈ W, F = face (hull (range f)) n) ∨
       (∃ x ∈ (range f).extremePoints ℝ, F = hull {x})) :=
  ⟨p.cone_bijection,p.facet_bijection,fun _ h => p.endpoints h,fun _ hn _ hm => p.adjacent hn hm,
    fun _ h => p.vertices h,fun _ hn _ hv => p.side_iff hn hv,fun _ => p.faces⟩

variable [T2Space X] [ConnectedSpace X] [FaithfulSMul T X]
  [TopologicalSpace.PseudoMetrizableSpace X]

theorem strata (l : Level i M b) (p : Stratified (M ∘ i) b W)
    (fr : ∀ y, FrameAt i l.pr b M r I y) :
    ∀ y, OrbitLabels (MulAction.stabilizer T y) (actives W (M (i y))) ∧
      (range (M ∘ i) ∈ 𝓝[{w : P6.Dual | w b = 1/2}] (M (i y)) ↔
       MulAction.stabilizer T y = ⊥) ∧
      (actives W (M (i y)) = ∅ → Nonempty (Product I (M ∘ i) y)) ∧
      (∀ n ∈ W, M (i y) ∈ openSide (range (M ∘ i)) n →
        Primitive n ∧ ∀ g : T, g • y = y ↔ ∃ t, wind n t = g) ∧
      (M (i y) ∈ (range (M ∘ i)).extremePoints ℝ →
        ∃ n ∈ W, ∃ m ∈ W, Adjacent (range (M ∘ i)) n m ∧
        actives W (M (i y)) = {n,m} ∧ BasisPair n m ∧
          WindPair (MulAction.stabilizer T y) n m) :=
  fun y => ⟨p.groups y,p.interior y,
    fun h => productAt l p.link (fr y) ((p.groups y).free.mp h),
    fun _ hn => p.open_side hn,p.corner⟩
end Geo
#print axioms Geo.globalMoment
#print axioms Geo.cone
#print axioms Geo.facets
#print axioms Geo.strata
