import Fwd.SmallCover
import HOne
import Loops

open P2Q P2Union P2T
namespace Fwd
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

/-- Genuine second rational homology of the first two quadrilateral patches. -/
theorem initial :
    (∀ x : I, Function.Bijective ((FundamentalGroup.map incA x).prod (FundamentalGroup.map incB x))) ∧
    Function.Bijective (P2T.signed 1 incA incB) ∧
    SimplyConnectedSpace U ∧
    FiniteDimensional ℚ (H 2 U) ∧ Module.finrank ℚ (H 2 U) = 0 ∧
    ∃ e : I ≃ₜ ℂ × Cstar × Cstar, ∀ x : I,
      (aCoord (incA x)).2.2 = (e x).2.1 ∧ (bCoord (incB x)).2.2 = (e x).2.2 := by
  obtain ⟨δ, hδ, hδ', _⟩ := Small.openCover A B opens.1 opens.2.1 1
  obtain ⟨fd,zero⟩ := P2One.h2_of_exact δ hδ hδ'
  exact ⟨P2Loop.bijective, P2One.bijective, simply, fd, zero,
    iCoord, fun x => ⟨incA_proj x,incB_proj x⟩⟩

#check initial
#print axioms initial
end Fwd
