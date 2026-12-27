import Mathlib.MeasureTheory.Measure.Prod

/-! # Countable chart comparisons -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace RoundTwo.Atlas
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem images (μ : Measure Y) (ν : Measure X) (f : X → Y) (D : Set X)
    (hd : MeasurableSet D) (hi : InjOn f D)
    (U : ℕ → Set X) (hu : ∀ i, MeasurableSet (U i)) (hc : D ⊆ ⋃ i, U i)
    (law : ∀ i A, MeasurableSet A → A ⊆ D → A ⊆ U i →
      MeasurableSet (f '' A) ∧ μ (f '' A) = ν A) :
    μ (f '' D) = ν D := by
  let V := fun i => D ∩ U i
  let W := disjointed V
  have sub (i) : W i ⊆ D ∩ U i := disjointed_subset V i
  have hm : ∀ i, MeasurableSet (W i) :=
    MeasurableSet.disjointed (fun i => hd.inter (hu i))
  have hl (i) := law i _ (hm i) ((sub i).trans inter_subset_left)
    ((sub i).trans inter_subset_right)
  have he : ⋃ i, W i = D := by
    unfold W V
    rw [iUnion_disjointed, ← inter_iUnion, inter_eq_self_of_subset_left hc]
  have hdj : Pairwise (fun i j => Disjoint (f '' W i) (f '' W j)) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,h⟩
    have e := hi (sub j hb).1 (sub i ha).1 h
    subst b
    exact disjoint_left.mp (disjoint_disjointed V hij) ha hb
  rw [← he, image_iUnion, measure_iUnion hdj (fun i => (hl i).1),
    measure_iUnion (disjoint_disjointed V) hm]
  exact tsum_congr (fun i => (hl i).2)

theorem product (μ : Measure (Y × X)) (ν : Measure X) (I : Set Y) (hm : MeasurableSet I)
    (c : ℝ≥0∞) (U : ℕ → Set X) (hu : ∀ i, MeasurableSet (U i)) (hc : ⋃ i, U i = univ)
    (law : ∀ i A, MeasurableSet A → A ⊆ U i → μ (I ×ˢ A) = c * ν A) :
    μ (I ×ˢ univ) = c * ν univ := by
  let W := disjointed U
  have hw : ∀ i, MeasurableSet (W i) := MeasurableSet.disjointed hu
  have he : ⋃ i, W i = univ := iUnion_disjointed.trans hc
  have hdj : Pairwise (fun i j => Disjoint (I ×ˢ W i) (I ×ˢ W j)) := by
    intro i j hij
    exact disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp (disjoint_disjointed U hij) ha.2 hb.2
  rw [← he, prod_iUnion, measure_iUnion hdj (fun i => hm.prod (hw i)),
    measure_iUnion (disjoint_disjointed U) hw, ← ENNReal.tsum_mul_left]
  exact tsum_congr (fun i => law i _ (hw i) (disjointed_subset U i))

end RoundTwo.Atlas
