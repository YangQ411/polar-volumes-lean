import RoundTwo.StrictRank

/-! # Cleared scalar relation with one fewer degree for parallel polygons -/
noncomputable section
namespace RoundTwo.Strict
open MvPolynomial Jets Finset Rank Residual
variable {n : ℕ} (P : CData n) {e : ℕ} {G H : Form ℚ}

theorem relation (r : Reduced P e G H) (hp : ∃ i j, i ≠ j ∧ P.Parallel i j)
    {k : ℕ} (hk : 2*(P.m-e) ≤ k) (hi : 2*n-2 ≤ k) (hpow : n*(budget n-1+2) ≤ k) :
    ∃ c : Fin (budget n-1+1) → ℚ, (∃ j, c j ≠ 0) ∧ ∃ y z : Rank.S ℚ (k-(P.m-e)),
      (∑ j, c j • cleared (X 2) P.D P.N n k j) = G * y.val + H * z.val := by
  have hb := smaller P r hp hk hi
  have hd : P.D.IsHomogeneous n := by
    simpa only [Fintype.card_fin,CData.D] using Cyclic.homogeneous_Dh P.a
  have hn : P.N.IsHomogeneous (n-3) := by
    simpa only [Fintype.card_fin,CData.N] using Cyclic.homogeneous_Nh P.σ P.a P.apex
  let f : Fin (budget n-1+1) → S ℚ k := fun j =>
    ⟨_,cleared_degree P.hn hpow (isHomogeneous_X _ 2) hd hn j⟩
  let u : Fin (budget n-1+1) → classes P e G H k := fun j =>
    ⟨(relations G H (P.m-e) k).mkQ (f j),f j,square_dvd_cleared (X 2) P.D P.N n k j,rfl⟩
  have h : ¬ LinearIndependent ℚ u := by
    intro hli
    have hc := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hc
    omega
  obtain ⟨c,he,hc⟩ := Fintype.not_linearIndependent_iff.mp h
  have hm : ∑ j, c j • f j ∈ relations G H (P.m-e) k := by
    have eq := congrArg (classes P e G H k).subtype he
    rw [map_sum,map_zero] at eq
    simp only [map_smul] at eq
    rw [← Submodule.Quotient.mk_eq_zero]
    change (relations G H (P.m-e) k).mkQ (∑ j, c j • f j) = 0
    rw [map_sum]
    simp only [map_smul]
    exact eq
  obtain ⟨a,⟨y,hy⟩,b,⟨z,hz⟩,hab⟩ := Submodule.mem_sup.mp hm
  refine ⟨c,hc,y,z,?_⟩
  have eq := congrArg (homogeneousSubmodule (Fin 3) ℚ k).subtype hab.symm
  rw [map_sum,map_add] at eq
  simp only [map_smul] at eq
  rw [hy,hz]
  exact eq

end RoundTwo.Strict
