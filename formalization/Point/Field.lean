import Equality.Loss
import Equality.Presentation

/-! The joint field of the two original coordinates, computed by minimum evaluation. -/

noncomputable section
namespace RoundFour

open RoundTwo RoundTwo.Polygon PolarVolumes.Area PolarVolumes.Incidence
open IntermediateField

variable {n : ℕ}

/-- Both coordinates generate a single intermediate field of the real numbers. -/
def jointField (z : Plane) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {z 0, z 1}

def jointDegree (z : Plane) : ℕ := Module.finrank ℚ (jointField z)

theorem jointField_le {z : Plane} {K : IntermediateField ℚ ℝ} :
    jointField z ≤ K ↔ ∀ j, z j ∈ K := by
  rw [jointField, IntermediateField.adjoin_le_iff]
  constructor
  · intro h j
    apply h
    fin_cases j <;> simp
  · intro h x hx
    rcases hx with rfl | hx
    · exact h 0
    · rw [Set.mem_singleton_iff] at hx
      exact hx.symm ▸ h 1

theorem coord_mem_jointField (z : Plane) (j : Fin 2) : z j ∈ jointField z :=
  (jointField_le (z := z)).mp le_rfl j

/-- Translating the origin by a rational vector preserves the embedded field. -/
theorem jointField_sub (z b : Plane) (hb : RationalPoint b) :
    jointField (z - b) = jointField z := by
  have rat (K : IntermediateField ℚ ℝ) (j : Fin 2) : b j ∈ K := by
    obtain ⟨q, hq⟩ := hb j
    rw [← hq]
    exact K.algebraMap_mem q
  apply le_antisymm
  · exact jointField_le.mpr fun j =>
      (jointField z).sub_mem (coord_mem_jointField z j) (rat _ j)
  · apply jointField_le.mpr
    intro j
    have h := (jointField (z - b)).add_mem (coord_mem_jointField (z - b) j) (rat _ j)
    simpa only [Pi.sub_apply, sub_add_cancel] using h

/-- Evaluation of a projected variable reads the corresponding coordinate. -/
theorem evalAt_coord (z : Plane) (j : Fin 2) :
    evalAt (xy z) (MvPolynomial.X j) = z j := by
  fin_cases j <;> simp [evalAt, Clearing.atPair, xy]

/-- Projected polynomials suffice even after localization. In the reverse
direction the finite-dimensional image is a field containing both coordinates. -/
theorem evaluation_range (P : CData n) (z : Plane) (e : Valid P →ₐ[ℚ] ℝ)
    (he : ∀ p, e (project P p) = evalAt (xy z) p) :
    e.range = (jointField z).toSubalgebra := by
  have hX (j : Fin 2) : e (project P (MvPolynomial.X j)) = z j :=
    (he _).trans (evalAt_coord z j)
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := project_surjective P a
    change e (project P p) ∈ jointField z
    rw [he]
    induction p using MvPolynomial.induction_on with
    | C q =>
      simpa only [evalAt, RingHom.comp_apply, MvPolynomial.map_C,
        Clearing.atPair, MvPolynomial.eval_C] using (jointField z).algebraMap_mem q
    | add p q hp hq =>
      rw [map_add]
      exact (jointField z).add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, evalAt_coord]
      exact (jointField z).mul_mem hp (coord_mem_jointField z j)
  · let := (valid_bound P).1
    have hf := (value_gap_iff e (value P)).1
    change jointField z ≤ e.range.toIntermediateField' hf
    exact jointField_le.mpr fun j => ⟨project P (MvPolynomial.X j), hX j⟩

/-- The joint-field comparison on every genuine polygon and in every
admissible presentation. All fields are taken inside the same real numbers. -/
theorem polygon_point_bound {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ)) :
    (∃! z, z ∈ interior (convexHull ℝ s) ∧
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z) ∧
    Nonempty (VertexCycle n (convexHull ℝ s)) ∧
    (∃ b ∈ interior (convexHull ℝ s), RationalPoint b) ∧
    ∀ T : VertexCycle n (convexHull ℝ s),
      ∀ b ∈ interior (convexHull ℝ s), RationalPoint b →
        (∃ P : CData n, Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T.polygon b) ∧
        ∀ P : CData n, Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T.polygon b →
          FiniteDimensional ℚ (Valid P) ∧ Module.finrank ℚ (Valid P) ≤ budget n ∧
          ∀ z ∈ interior (convexHull ℝ s),
            IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z →
            let V := Minimum.area (convexHull ℝ s) z
            let d := Module.finrank ℚ ℚ⟮V⟯
            ∃ e : Valid P →ₐ[ℚ] ℝ, (∀ p, e (project P p) = evalAt (xy (z-b)) p) ∧
              e (value P) = V ∧ jointField (z-b) = jointField z ∧
              e.range = (jointField z).toSubalgebra ∧
              FiniteDimensional ℚ ℚ⟮V⟯ ∧ FiniteDimensional ℚ (jointField z) ∧
              ℚ⟮V⟯ ≤ jointField z ∧
              d ≤ jointDegree z ∧ jointDegree z ≤ Module.finrank ℚ (Valid P) ∧
              (d = budget n → ℚ⟮V⟯ = jointField z) := by
  obtain ⟨hu, ht, ho, h⟩ := polygon_equality hs hq hd hn count
  refine ⟨hu, ht, ho, ?_⟩
  intro T b hb hr
  obtain ⟨hp, hP⟩ := h T b hb hr
  refine ⟨hp, ?_⟩
  intro P ea
  obtain ⟨hfin, hle, _, hmin⟩ := hP P ea
  refine ⟨hfin, hle, ?_⟩
  intro z hz hm
  obtain ⟨_, _, _, e, he, hv, _, hbounds, _, _, _, _, _, _, hV, _⟩ := hmin z hz hm
  let := hfin
  have htr := jointField_sub z b hr
  have her := evaluation_range P (z-b) e he
  rw [htr] at her
  have hf : FiniteDimensional ℚ e.range := Module.Finite.range e.toLinearMap
  obtain ⟨_, hi, hgap⟩ := value_gap_iff e (value P)
  rw [hv, her] at hi hgap
  rw [her] at hbounds hf
  refine ⟨e, he, hv, htr, her, hV, hf, hi, hbounds.1, hbounds.2, ?_⟩
  intro hext
  apply IntermediateField.toSubalgebra_injective
  by_contra hne
  exact (not_lt_of_ge ((hbounds.2.trans hle).trans hext.ge)) (hgap.mpr hne)

/-- Consequences that no longer refer to a cycle, origin or presentation. -/
theorem point_degree {s : Set Plane} (hs : s.Finite) (hq : ∀ x ∈ s, RationalPoint x)
    (hd : (interior (convexHull ℝ s)).Nonempty) (hn : 3 ≤ n)
    (count : Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ))
    (z : Plane) (hz : z ∈ interior (convexHull ℝ s))
    (hm : IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z) :
    let V := Minimum.area (convexHull ℝ s) z
    FiniteDimensional ℚ (jointField z) ∧ ℚ⟮V⟯ ≤ jointField z ∧
    Module.finrank ℚ ℚ⟮V⟯ ≤ jointDegree z ∧ jointDegree z ≤ budget n ∧
    (Module.finrank ℚ ℚ⟮V⟯ = budget n → ℚ⟮V⟯ = jointField z) := by
  obtain ⟨_, ⟨T⟩, ⟨b, hb, hr⟩, h⟩ := polygon_point_bound hs hq hd hn count
  obtain ⟨⟨P, ea⟩, hP⟩ := h T b hb hr
  obtain ⟨_, hle, hmin⟩ := hP P ea
  obtain ⟨_, _, _, _, _, _, hf, hi, h₁, h₂, hrec⟩ := hmin z hz hm
  exact ⟨hf, hi, h₁, h₂.trans hle, hrec⟩

end RoundFour
