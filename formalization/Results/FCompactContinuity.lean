import Results.FCompactTensor
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set Matrix
open scoped Topology ContDiff Matrix MatrixOrder Kronecker ComplexOrder Matrix.Norms.Elementwise
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

open Metric

def inverseRange (B : ℝ) : Set (Sq ℂ × Sq ℂ) :=
  ((closedBall 0 B) ×ˢ (closedBall 0 B)) ∩
    {x | x.1.PosSemidef ∧ x.2.PosSemidef ∧ x.1 * x.2 = 1}

theorem inverse_compact (B : ℝ) : IsCompact (inverseRange B) := by
  apply ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
  exact (isClosed_setOfPred_posSemidef.preimage continuous_fst).inter
    ((isClosed_setOfPred_posSemidef.preimage continuous_snd).inter
      (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const))

theorem inverse_pos {B : ℝ} {GH : Sq ℂ × Sq ℂ} (h : GH ∈ inverseRange B) :
    GH.1.PosDef ∧ GH.2.PosDef := by
  obtain ⟨_,hg,hh,he⟩ := h
  have hu : IsUnit (GH.1 * GH.2) := he.symm ▸ isUnit_one
  exact ⟨hg.posDef_iff_isUnit.mpr (isUnit_of_mul_isUnit_left hu),
    hh.posDef_iff_isUnit.mpr (isUnit_of_mul_isUnit_right hu)⟩

variable {T : Type} [TopologicalSpace T] {G H P : T → Sq ℂ} {Q X : T → Fam ℂ}

@[fun_prop] lemma pair_cont (hg : Continuous G) (hh : Continuous H) (hq : Continuous Q)
    (hx : Continuous X) : Continuous fun z => pair (G z) (H z) (Q z) (X z) := by
  unfold pair
  fun_prop

@[fun_prop] lemma gain_cont (hg : Continuous G) (hh : Continuous H)
    (hx : Continuous X) : Continuous fun z => traceGain (G z) (H z) (X z) := by
  unfold traceGain
  fun_prop

@[fun_prop] lemma forcing_cont (hh : Continuous H) (hp : Continuous P)
    (hq : Continuous Q) (hx : Continuous X) :
    Continuous fun z => forcing (H z) (P z) (Q z) (X z) := by
  unfold forcing
  fun_prop

@[fun_prop] lemma correction_cont (hh : Continuous H) (hp : Continuous P)
    (hq : Continuous Q) (hx : Continuous X) :
    Continuous fun z => correction (H z) (P z) (Q z) (X z) := by
  unfold correction
  fun_prop

@[fun_prop] lemma lower_cont (hg : Continuous G) (hh : Continuous H) (hp : Continuous P)
    (hq : Continuous Q) (hx : Continuous X) :
    Continuous fun z => lower (G z) (H z) (P z) (Q z) (X z) := by
  unfold lower
  fun_prop

#print axioms inverse_pos
#print axioms lower_cont
end PolarVolumes.LocalLift.Calabi