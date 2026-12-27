import RoundTwo.BoundaryRows
import RoundTwo.BoundaryDeriv
import RoundTwo.BoundaryPoles
import RoundTwo.BoundarySelection
import RoundTwo.BoundaryChain

noncomputable section
namespace RoundTwo.Boundary
open MvPolynomial Gen Finset

variable {n : ℕ} {k : Type} [Field k] [CharZero k] [Algebra (K n) k]
  [Algebra.IsSeparable (K n) k]

theorem vary (x : Fin 3 → k) (hz : x 2 = 0 ∨ x 2 = 1)
    (h₀ : eval x (pderiv 0 (Cyclic.Nh (σ n) (liftRows n k) 0)) = 0)
    (h₁ : eval x (pderiv 1 (Cyclic.Nh (σ n) (liftRows n k) 0)) = 0)
    (hn : eval x (Cyclic.Nh (σ n) (liftRows n k) 0) = 0)
    (r : k × k) :
    eval x (Cyclic.Nh (σ n) (Function.update (liftRows n k) 0 r) 0) = 0 := by
  let a := liftRows n k
  obtain ⟨δ,hδ⟩ := directional_derivative (n := n) 0 (r.1 - (a 0).1) (r.2 - (a 0).2)
  have he : δ (x 2) = 0 := by
    rcases hz with h|h <;> simp [h]
  have hap : δ (a 0).1 = (Function.update a 0 r 0).1 - (a 0).1 := by
    rw [Function.update_self]
    exact (hδ 0 false).trans (by simp)
  have hb : δ (a 0).2 = (Function.update a 0 r 0).2 - (a 0).2 := by
    rw [Function.update_self]
    exact (hδ 0 true).trans (by simp)
  have hr (i : Index n) (hi : i ≠ 0) :
      Function.update a 0 r i = a i ∧ δ (a i).1 = 0 ∧ δ (a i).2 = 0 :=
    ⟨Function.update_of_ne hi _ _, (hδ i false).trans (by simp [hi]),
      (hδ i true).trans (by simp [hi])⟩
  have hm := vary_apex δ x (σ n) a (Function.update a 0 r) 0 he hap hb hr
  rw [fixed, hn, h₀, h₁, map_zero, mul_zero,mul_zero,sub_zero,sub_zero,sub_zero] at hm
  exact hm.symm

theorem no_singular (x : Fin 3 → k) (hz : x 2 = 0 ∨ x 2 = 1)
    (hx : x 0 ≠ 0 ∨ x 1 ≠ 0)
    (hd : eval x (Cyclic.Dh (liftRows n k)) ≠ 0)
    (h₀ : eval x (Fh (liftRows n k) 0) = 0)
    (h₁ : eval x (Fh (liftRows n k) 1) = 0) :
    eval x (Cyclic.Nh (σ n) (liftRows n k) 0) ≠ 0 := by
  intro hn
  let a := liftRows n k
  have hp (s : Fin 3) (he : eval x (Fh a s) = 0) :
      eval x (pderiv s (Cyclic.Nh (σ n) a 0)) = 0 := by
    rw [Fh,Cyclic.Fh,map_sub,map_mul,map_mul,hn,zero_mul,sub_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hd
  have hs (i : Index n) : eval x (Cyclic.L (a i)) ≠ 0 := by
    intro he
    apply hd
    rw [Cyclic.Dh,map_prod]
    exact prod_eq_zero (mem_univ i) he
  have g : General a := map_general _ (generic_general n) (algebraMap (K n) k)
  let o : Index n := 0
  obtain ⟨r,hr,ht⟩ := select_row _ _ x (g.pair _ _ (Cyclic.rotate_neighbors_ne n o)) (hs _) hx
  let b := Function.update a o r
  have hu (i) (hi : i ≠ o) : b i = a i := Function.update_of_ne hi _ _
  have hev : b o = r := Function.update_self _ _ _
  have hb : eval x (Cyclic.L (b o)) = 0 := by rw [hev]; exact hr
  have hw (i) (hi : i ≠ o) : eval x (Cyclic.L (b i)) ≠ 0 := by rw [hu i hi]; exact hs i
  have htri : Cyclic.tri (b ((σ n).symm o)) (b o) (b (σ n o)) ≠ 0 := by
    rw [hu _ (prev_ne o),hev,hu _ (Cyclic.rotate_ne n o)]
    exact ht
  exact single_pole b x o hb hw htri (vary x hz (hp 0 h₀) (hp 1 h₁) hn r)

end RoundTwo.Boundary
