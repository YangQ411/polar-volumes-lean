import Wach.BoundAffine

noncomputable section
namespace Wach.Bound.Affine
open MvPolynomial Cyclic
variable {K : Type} [Field K]

theorem exact_lift (q : MvPolynomial (Fin 2) K) :
    ∃ p : MvPolynomial (Fin 3) K, p.IsHomogeneous q.totalDegree ∧ Zchart p = q := by
  obtain ⟨k,p,hp,e⟩ := lift_binary q
  induction k generalizing p with
  | zero =>
    have a : q.totalDegree = 0 := Nat.eq_zero_of_le_zero (e ▸ degree_Zchart hp)
    exact ⟨p,a.symm ▸ hp,e⟩
  | succ k ih =>
    by_cases h : leading p = 0
    · obtain ⟨r,hr,er⟩ := split hp
      rw [er,h,map_zero,zero_add,map_mul,show Zchart (X 2 : MvPolynomial (Fin 3) K) = 1 by
        simp [Zchart],one_mul] at e
      exact ih r hr e
    have a := exact_degree hp h
    rw [e] at a
    exact ⟨p,a.symm ▸ hp,e⟩

theorem lift_divisor {q : MvPolynomial (Fin 2) K} {p F : MvPolynomial (Fin 3) K}
    (hp : p.IsHomogeneous q.totalDegree) (e : Zchart p = q)
    {d : ℕ} (h : F.IsHomogeneous d) (hd : (Zchart F).totalDegree = d)
    (hn : Zchart F ≠ 0) (a : q ∣ Zchart F) : p ∣ F := by
  obtain ⟨r,hr⟩ := a
  rw [hr] at hd hn
  obtain ⟨R,hR,eR⟩ := exact_lift r
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hd
  have hpr := hp.mul hR
  rw [hd] at hpr
  exact ⟨R,sub_eq_zero.mp (injective_zero (h.sub hpr)
    (by rw [map_sub,map_mul,e,eR,hr,sub_self]))⟩

theorem affine_coprime {F G : MvPolynomial (Fin 3) K} {d : ℕ} (hd : 0 < d)
    (hf : F.IsHomogeneous d) (hg : G.IsHomogeneous d)
    (ef : (Zchart F).totalDegree = d) (eg : (Zchart G).totalDegree = d)
    (hc : IsRelPrime F G) : IsRelPrime (Zchart F) (Zchart G) := by
  have nf : Zchart F ≠ 0 := by intro e; rw [e,totalDegree_zero] at ef; omega
  have ng : Zchart G ≠ 0 := by intro e; rw [e,totalDegree_zero] at eg; omega
  intro q a b
  obtain ⟨p,hp,e⟩ := exact_lift q
  have hu : IsUnit p := hc (lift_divisor hp e hf ef nf a) (lift_divisor hp e hg eg ng b)
  rw [← e]
  exact hu.map Zchart

end Wach.Bound.Affine
