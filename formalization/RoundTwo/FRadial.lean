import RoundTwo.FMetric
import RoundTwo.FAtlas

/-! # The local definition of metric measure and its radial consequence -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace RoundTwo.FG
open FMetric

/-- A metric chart in parametrization direction. Its last field is the
coordinate definition of Riemannian measure on arbitrary Borel pieces.
The index order for the matrix is the displayed coordinate order. -/
structure MetricChart {X T ι : Type} [MeasureSpace X] [TopologicalSpace X]
    [MeasurableSpace T] [Fintype ι] [DecidableEq ι]
    (μ : Measure T) (U : Set X) (f : X → T) (G : X → Matrix ι ι ℝ) : Prop where
  opened : IsOpen U
  injective : InjOn f U
  inverse_borel : ∀ A, MeasurableSet A → MeasurableSet (U ∩ f ⁻¹' A)
  borel : ∀ A, MeasurableSet A → A ⊆ U → MeasurableSet (f '' A)
  riemannian : ∀ A, MeasurableSet A → A ⊆ U →
    μ (f '' A) = ∫⁻ p in A, density (G p)

variable {L : Type} [MeasurableSpace L]
def region (L : Type) : Set (ℝ × L) := Ioc (0:ℝ) 1 ×ˢ univ

/-- Link coordinates and the corresponding product coordinates of the
punctured cone. Positive radii only, no mass at the apex is used. -/
structure Radial (ν : Measure L) (μ : Measure (ℝ × L)) where
  U : ℕ → Set Point
  f : ℕ → Point → L
  g : ℕ → Point → LinkGram
  meas : ∀ i, Measurable fun p => density (g i p)
  charts : ∀ i, MetricChart ν (U i) (f i) (g i)
  cover : (⋃ i, f i '' U i) = univ
  product : ∀ i, MetricChart μ (Ioi (0:ℝ) ×ˢ U i) (Prod.map id (f i))
    (fun z => radialGram z.1 (g i z.2))

variable {ν : Measure L} {μ : Measure (ℝ × L)}

theorem radial (a : Radial ν μ) :
    μ (region L) = ENNReal.ofReal (1/6) * ν univ := by
  refine Atlas.product μ ν _ measurableSet_Ioc _ _ (fun i =>
    (a.charts i).borel _ (a.charts i).opened.measurableSet Subset.rfl) a.cover ?_
  intro i A hA hs
  let B := a.U i ∩ a.f i ⁻¹' A
  have hb : MeasurableSet B := (a.charts i).inverse_borel A hA
  have he : a.f i '' B = A := by
    refine Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro p hp
    obtain ⟨q,hq,rfl⟩ := hs hp
    exact ⟨q,⟨hq,hp⟩,rfl⟩
  have eq : (Prod.map (id : ℝ → ℝ) (a.f i)) '' (Ioc 0 1 ×ˢ B) = Ioc 0 1 ×ˢ A := by
    rw [prodMap_image_prod, image_id, he]
  rw [← eq, (a.product i).riemannian _ (measurableSet_Ioc.prod hb)
    (fun _ h => ⟨h.1.1,h.2.1⟩), FMetric.radial _ _ (a.meas i),
    ← (a.charts i).riemannian B hb inter_subset_left, he]

/-- Ordinary coordinates at lower orbits, with one real coordinate
zero on the indicated piece. Different pieces may use different charts. -/
structure Strata (μ : Measure (ℝ × L)) (S : Set (ℝ × L)) where
  U : ℕ → Set (ℝ × Point)
  f : ℕ → (ℝ × Point) → ℝ × L
  g : ℕ → ℝ × Point → Matrix (Unit ⊕ Fin 5) (Unit ⊕ Fin 5) ℝ
  charts : ∀ i, MetricChart μ (U i) (f i) (g i)
  cover : S ⊆ ⋃ i, f i '' (U i ∩ ({0} ×ˢ univ))

theorem strata_null {S : Set (ℝ × L)} (a : Strata μ S) : μ S = 0 := by
  apply measure_mono_null a.cover
  apply measure_iUnion_null
  intro i
  rw [(a.charts i).riemannian _ ((a.charts i).opened.measurableSet.inter
    ((measurableSet_singleton _).prod MeasurableSet.univ)) inter_subset_left]
  have hv : volume (({0} : Set ℝ) ×ˢ (univ : Set Point)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rw [Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_right hv)]
  simp

end RoundTwo.FG
