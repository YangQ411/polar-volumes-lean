import Wach.R14_GENERIC

namespace Wach
open Table
variable {K : Type*} [Field K] [CharZero K] (P : Frame K 4)

def Frame.paramCrit (u : Cells K) (x : Pt K) :=
  P.Valid x ∧ crit P.ratio u (P.prob x)

theorem Frame.param_iff (hi : P.Incident) (hk : ∀ i, P.k i ≠ 0) (u : Cells K)
    (hu : P.dataTest u ≠ 0) (x : Pt K) :
    P.paramCrit u x ↔ ∃ p, (openPoint P.ratio p ∧ crit P.ratio u p) ∧ x=P.bary p := by
  constructor
  · exact fun hx => ⟨_,⟨P.containment hk hx.1,hx.2⟩,(P.precision (by decide) hi x hx.1.2).symm⟩
  · rintro ⟨p,⟨hp,hc⟩,rfl⟩
    obtain ⟨hv,he⟩ := P.validRecovery hi hk (P.test_ok hk hu).2 hp hc
    exact ⟨hv,by rw [he]; exact hc⟩

theorem R14_DEGREE_TWO [IsAlgClosed K] (hi : P.Incident) (hk : ∀ i, P.k i ≠ 0)
    (hd : P.ratio ≠ 1) (u : Cells K) (hu : P.dataTest u ≠ 0) :
    ∃ p q, p ≠ q ∧ P.bary p ≠ P.bary q ∧
      (∀ z, openPoint P.ratio z ∧ crit P.ratio u z ↔ z=p ∨ z=q) ∧
      (∀ x, P.paramCrit u x ↔ x=P.bary p ∨ x=P.bary q) := by
  obtain ⟨g,a⟩ := P.test_ok hk hu
  obtain ⟨p,q,hpq,h⟩ := degreeTwo hd g
  obtain ⟨hp,cp⟩ := (h p).mpr (.inl rfl)
  obtain ⟨hq,cq⟩ := (h q).mpr (.inr rfl)
  refine ⟨p,q,hpq,?_,h,fun x => ?_⟩
  · intro he
    apply hpq
    exact (P.validRecovery hi hk a hp cp).2.symm.trans
      ((congrArg P.prob he).trans (P.validRecovery hi hk a hq cq).2)
  · rw [P.param_iff hi hk u hu]
    simp_rw [h]
    simp [or_and_right,exists_or]
end Wach
