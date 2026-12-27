import Sharp.Domain
noncomputable section
namespace Sharp
open RoundTwo.Gen

/-- The location of the unit corner is fixed even for arbitrary remaining vertices. -/
theorem anchored {m : ℕ} (p : Index m → V ℤ) (hc : p (iC m) = (0,1))
    (ho : p (iO m) = (0,0)) (hx : p (iX m) = (1,0)) :
    Full p ∧ UnitCorner p ∧
    σ m (iC m) = iO m ∧ σ m (iO m) = iX m ∧
    |det (p (iO m)-p (iC m)) (p (iX m)-p (iO m))| = 1 := by
  have h := anchor_span hc ho hx
  refine ⟨h.1,h.2,?_,?_,?_⟩
  · apply Fin.ext
    rw [coe_finRotate]
    simp [iC,iO,Fin.ext_iff]
  · apply Fin.ext
    rw [coe_finRotate]
    simp [iO,iX,Fin.ext_iff]
  · rw [hc,ho,hx]
    norm_num [det]

#print axioms anchored
end Sharp
