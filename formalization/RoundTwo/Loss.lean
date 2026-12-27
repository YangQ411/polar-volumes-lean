import RoundTwo.LossRank
import RoundTwo.Common

/-! # Residual loss after removal of the common factor -/

namespace RoundTwo.Loss

/-- The actual reduced pair admits the explicit crossing maps and residual bound. -/
theorem R8c_LOSS {n : ℕ} (P : CData n) :
    ∃ e G H, Reduced P e G H ∧ Estimate P e G H := by
  obtain ⟨e,G,H,r,_⟩ := (Common.R8b_COMMON P).2
  exact ⟨e,G,H,r,estimate P r⟩

end RoundTwo.Loss
