import R4.Main
import RoundTwo.ClearingModel

/-! Evaluation on the full localized quotient in the normalized affine chart. -/

noncomputable section
namespace RoundFour

open RoundTwo RoundTwo.Polygon PolarVolumes.Area PolarVolumes.Incidence

variable {n : ℕ} (P : CData n)

/-- The critical value N/D, represented by the polynomial N²U with U = 1/(ND). -/
def value : Valid P :=
  project P (Cyclic.N P.σ P.a P.apex) ^ 2 * IsLocalization.Away.invSelf (nd P)

theorem value_mul_D :
    value P * project P (Cyclic.D P.a) = project P (Cyclic.N P.σ P.a P.apex) := by
  have h : project P (Cyclic.N P.σ P.a P.apex * Cyclic.D P.a) *
      IsLocalization.Away.invSelf (nd P) = 1 :=
    IsLocalization.Away.mul_invSelf (S := Valid P) (nd P)
  rw [map_mul] at h
  unfold value
  calc
    _ = project P (Cyclic.N P.σ P.a P.apex) *
        (project P (Cyclic.N P.σ P.a P.apex) * project P (Cyclic.D P.a) *
          IsLocalization.Away.invSelf (nd P)) := by ring
    _ = _ := by rw [h, mul_one]

/-- Descent at any valid affine zero. The universal property is used before
any argument about fields, reducedness or injectivity. -/
theorem lift_evaluation (x : ℝ × ℝ)
    (hf : ∀ j, evalAt x (Cyclic.F P.σ P.a P.apex j) = 0)
    (hu : evalAt x (Cyclic.N P.σ P.a P.apex * Cyclic.D P.a) ≠ 0) :
    ∃ e : Valid P →ₐ[ℚ] ℝ, ∀ p, e (project P p) = evalAt x p := by
  have hk : criticalIdeal P ≤ RingHom.ker (evalAt x) := by
    apply Ideal.span_le.mpr
    intro p hp
    rcases Set.mem_insert_iff.mp hp with h | h
    · rw [h]; exact hf 0
    · rw [Set.mem_singleton_iff.mp h]; exact hf 1
  let g : Critical P →+* ℝ :=
    Ideal.Quotient.lift (criticalIdeal P) (evalAt x) (fun _ h => hk h)
  have hunit : IsUnit (g (nd P)) := isUnit_iff_ne_zero.mpr hu
  refine ⟨(IsLocalization.Away.lift (nd P) (S := Valid P) hunit).toRatAlgHom, fun p => ?_⟩
  exact IsLocalization.Away.lift_eq (S := Valid P) (nd P) hunit
    (Ideal.Quotient.mk (criticalIdeal P) p)

/-- Every presentation has the required evaluation at the actual minimum. -/
theorem VertexCycle.minimum_eval {K : Set Plane} (T : VertexCycle n K)
    (b : Plane) (hb : b ∈ interior K)
    (ea : Cyclic.specialize P.a (algebraMap ℚ ℝ) = facets T.polygon b)
    (z : Plane) (hz : z ∈ interior K)
    (hm : IsMinOn (Minimum.area K) (interior K) z) :
    evalAt (xy (z-b)) (Cyclic.N P.σ P.a P.apex) ≠ 0 ∧
    evalAt (xy (z-b)) (Cyclic.D P.a) ≠ 0 ∧
    (∀ j, evalAt (xy (z-b)) (Cyclic.F P.σ P.a P.apex j) = 0) ∧
    ∃ e : Valid P →ₐ[ℚ] ℝ, (∀ p, e (project P p) = evalAt (xy (z-b)) p) ∧
      e (value P) = Minimum.area K z := by
  let : NeZero n := ⟨by have := T.hn; omega⟩
  have hb' : b ∈ interior T.polygon.body := by rwa [T.body]
  have hz' : z ∈ interior T.polygon.body := by rwa [T.body]
  have hm' : IsMinOn (Minimum.area T.polygon.body) (interior T.polygon.body) z := by
    rwa [T.body]
  obtain ⟨_, hn, _, hf, _⟩ := Clearing.minimum_value P.apex T.polygon b z hb' hz' hm'
  have ec : cyclic T.polygon = P.σ := Equiv.ext (fun _ => rfl)
  rw [ec] at hn hf
  have hn' : evalAt (xy (z-b)) (Cyclic.N P.σ P.a P.apex) ≠ 0 := by
    simpa only [evalAt, RingHom.comp_apply, Cyclic.map_N, ea] using hn
  have hf' (j) : evalAt (xy (z-b)) (Cyclic.F P.σ P.a P.apex j) = 0 := by
    simpa only [evalAt, RingHom.comp_apply, Cyclic.map_F, ea] using hf j
  obtain ⟨hd, ha⟩ := T.area b hb P ea z hz
  obtain ⟨e, he⟩ := lift_evaluation P (xy (z-b)) hf' (by rw [map_mul]; exact mul_ne_zero hn' hd)
  refine ⟨hn', hd, hf', e, he, ?_⟩
  rw [ha, eq_div_iff hd, ← he, ← he, ← map_mul, value_mul_D]

end RoundFour
