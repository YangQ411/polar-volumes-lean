import RoundTwo.BoundaryPoles
import RoundTwo.BoundaryRows
import RoundTwo.AffineChart

noncomputable section
namespace RoundTwo.Boundary
open MvPolynomial Gen

variable {n : ℕ} {k : Type} [Field k] [CharZero k]

/-- At the direction of a single pole, the leading numerator is nonzero. -/
theorem leading_ne (a : Index n → k × k) (g : General a) :
    Affine.leading (Cyclic.Nh (σ n) a 0) ≠ 0 := by
  let x : Fin 3 → k := ![(a 0).2, -(a 0).1,0]
  have hi : eval x (Cyclic.L (a 0)) = 0 := by
    simp [x,Cyclic.L]
    ring
  have hj (j) (h : j ≠ 0) : eval x (Cyclic.L (a j)) ≠ 0 := by
    have eq : eval x (Cyclic.L (a j)) = Cyclic.det (a 0) (a j) := by
      simp [x,Cyclic.L,Cyclic.det]
      ring
    rw [eq]
    exact g.pair _ _ h.symm
  intro he
  obtain ⟨p,hp⟩ := Affine.ker_leading.mp he
  apply single_pole a x _ hi hj (triple_ne a g _)
  rw [hp,map_mul,eval_X,show x 2 = 0 from rfl,zero_mul]

theorem numerator_degree (a : Index n → k × k) (g : General a) :
    (N a).totalDegree = n := by
  apply Affine.exact_degree _ (leading_ne a g)
  simpa only [Index,Fintype.card_fin,Nat.add_sub_cancel] using Cyclic.homogeneous_Nh (σ n) a 0

theorem triangle_constant :
    ∃ c : K 0, c ≠ 0 ∧ Cyclic.Nh (σ 0) (rows 0) 0 = C c := by
  have hh : (Cyclic.Nh (σ 0) (rows 0) 0).IsHomogeneous 0 := by
    simpa only [Index,Fintype.card_fin,Nat.add_sub_cancel] using Cyclic.homogeneous_Nh (σ 0) (rows 0) 0
  have e := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hh)
  refine ⟨_,?_,e⟩
  intro hz
  apply leading_ne (rows 0) (generic_general 0)
  rw [e,hz,map_zero,map_zero]

end RoundTwo.Boundary
