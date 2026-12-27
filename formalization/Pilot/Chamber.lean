import Pilot.Arithmetic
import Pilot.Cone

/-! The project specialization interface. No incidence or scalar input is assumed. -/

namespace Pilot
open RoundTwo.Gen PolarVolumes.Incidence

theorem chamber (k : ℕ) (F : Polynomial (Params k)) (hp : F.IsPrimitive)
    (hd : 0 < F.natDegree) (hi : Irreducible (F.map (algebraMap (Params k) (K k))))
    (g : Params k) (hg : g ≠ 0) :
    ∃ t : Index k × Bool → ℤ,
      (fun i => ((t (i,false) : ℝ), (t (i,true) : ℝ))) ∈ strictRows (σ k) ∧
      MvPolynomial.eval (fun i => (t i : ℚ)) g ≠ 0 ∧
      (F.map (MvPolynomial.eval fun i => (t i : ℚ))).natDegree = F.natDegree ∧
      Irreducible (F.map (MvPolynomial.eval fun i => (t i : ℚ))) := by
  obtain ⟨a, ha, b, good⟩ := progression k F hp hd hi g hg
  obtain ⟨t, ht, hc⟩ := cone k a ha b
  exact ⟨t, hc, good t ht⟩

/-- Identify the historical incidence evaluation with the flat parameter map. -/
theorem eval_rows (k : ℕ) (t : Index k × Bool → ℤ) :
    (tupleEval ℚ (fun i : Index k => ((t (i,false) : ℚ), (t (i,true) : ℚ)))).toRingHom =
      MvPolynomial.eval (fun i => (t i : ℚ)) := by
  apply MvPolynomial.ringHom_ext
  · intro q
    simp [tupleEval]
  · rintro ⟨i,b⟩
    cases b <;> simp [tupleEval]

/-- Form used by a subsequent generic incidence specialization.
The row and polynomial data are over the rationals, and the strict inequalities over the reals. -/
theorem chamber_tuple (k : ℕ) (F : Polynomial (Params k)) (hp : F.IsPrimitive)
    (hd : 0 < F.natDegree) (hi : Irreducible (F.map (algebraMap (Params k) (K k))))
    (g : Params k) (hg : g ≠ 0) :
    ∃ q : Index k → ℚ × ℚ,
      (fun i => (((q i).1 : ℝ), ((q i).2 : ℝ))) ∈ strictRows (σ k) ∧
      tupleEval ℚ q g ≠ 0 ∧
      (F.map (tupleEval ℚ q).toRingHom).natDegree = F.natDegree ∧
      Irreducible (F.map (tupleEval ℚ q).toRingHom) := by
  obtain ⟨t, ht, hv, hdeg, hirr⟩ := chamber k F hp hd hi g hg
  refine ⟨fun i => ((t (i,false) : ℚ), (t (i,true) : ℚ)), ?_, ?_, ?_, ?_⟩
  · simpa using ht
  · rw [← eval_rows k t] at hv
    exact hv
  · rw [eval_rows]
    exact hdeg
  · rw [eval_rows]
    exact hirr
end Pilot
