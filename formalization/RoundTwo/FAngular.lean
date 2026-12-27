import RoundTwo.FOrbit
import RoundTwo.FRadial

/-! # Angular integration on the punctured cone -/
noncomputable section
open MeasureTheory Set PolarVolumes.Area
open scoped ENNReal
namespace RoundTwo.FG
open FMetric FA FC

/-- Coordinate Hamilton equations in the generator directions, and
skew symmetry. No condition selecting a Lagrangian section is needed. -/
structure Hamilton (O : AGram) : Prop where
  skew : ∀ i j, O i j = -O j i
  mixed : ∀ i j, O (.inr i) (.inl j) = -(1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  vertical : ∀ i j, O (.inr i) (.inr j) = 0

theorem blocks {O : AGram} (h : Hamilton O) :
    O = omegaB (fun i j => O (.inl i) (.inl j)) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => rfl
    | inr j =>
      rw [h.skew,h.mixed,neg_neg]
      change (1 : Matrix (Fin 3) (Fin 3) ℝ) j i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
      simp [Matrix.one_apply,eq_comm]
  | inr i =>
    cases j with
    | inl j => exact h.mixed i j
    | inr j => exact h.vertical i j

def Compatible {ι : Type} [Fintype ι] [DecidableEq ι] (O G J : Matrix ι ι ℝ) : Prop :=
  0 < G.det ∧ J * J = -1 ∧ O * J = G

theorem density_one {ι : Type} [Fintype ι] [DecidableEq ι] {O G J : Matrix ι ι ℝ}
    (ho : UnitCompatible O) (h : Compatible O G J) : density G = 1 :=
  ho G J h.1 h.2.1 h.2.2

variable {L : Type} [MeasurableSpace L] {P : Set Plane} {x : Plane}

/-- Local metric descriptions in angular lifts of the free orbit charts.
All chart laws concern arbitrary coordinate pieces, at all radii. -/
structure Angular (μ : Measure (ℝ × L)) (a : Orbits L P x) where
  U : ℕ → Set Coord
  G : ℕ → Coord → AGram
  O : ℕ → Coord → AGram
  J : ℕ → Coord → AGram
  charts : ∀ i, MetricChart μ (U i) a.param (G i)
  cover : (⋃ i, U i) = interior (cone P) ×ˢ univ
  contraction : ∀ i z, z ∈ U i → Hamilton (O i z)
  kahler : ∀ i z, z ∈ U i → Compatible (O i z) (G i z) (J i z)

variable {μ : Measure (ℝ × L)} {a : Orbits L P x}

theorem free_measure (b : Angular μ a) :
    μ (a.param '' domain P x) = volume (domain P x) := by
  refine Atlas.images μ volume a.param _ (domain_borel P x) (single a) b.U
    (fun i => (b.charts i).opened.measurableSet) ?_ ?_
  · rw [b.cover]
    exact fun z hz => ⟨hz.1.2,mem_univ _⟩
  intro i A hm _ hs
  refine ⟨(b.charts i).borel A hm hs,?_⟩
  rw [(b.charts i).riemannian _ hm hs]
  calc
    _ = ∫⁻ _z in A, (1 : ℝ≥0∞) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm] with z hz
      have hu : UnitCompatible (b.O i z) := by
        rw [blocks (b.contraction i z (hs hz))]
        exact angularB _
      exact density_one hu (b.kahler i z (hs hz))
    _ = volume A := by simp

def exceptional (a : Orbits L P x) : Set (ℝ × L) :=
  {p | 0 < p.1 ∧ a.toContact.mom p ∈ frontier (cone P)}

theorem angular (b : Angular μ a) (d : Strata μ (exceptional a)) :
    μ (region L) = volume (cut P x 3 (1/2)) * ENNReal.ofReal period ^ 3 := by
  rw [← domain_volume, ← free_measure b, image_regular]
  refine le_antisymm ?_ (measure_mono fun p h => ⟨h.1,mem_univ _⟩)
  have h : region L ⊆ {p | p.1 ∈ Ioc (0:ℝ) 1 ∧
      a.toContact.mom p ∈ interior (cone P)} ∪ exceptional a := by
    intro p hp
    by_cases ht : a.toContact.mom p ∈ interior (cone P)
    · exact Or.inl ⟨hp.1,ht⟩
    · exact Or.inr ⟨hp.1.1,subset_closure (a.into p hp.1.1),ht⟩
  exact (measure_mono h).trans ((measure_union_le _ _).trans (by rw [strata_null d,add_zero]))

end RoundTwo.FG
