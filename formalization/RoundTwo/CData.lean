import RoundTwo.CyclicDegree
import RoundTwo.CyclicRestriction

noncomputable section
namespace RoundTwo
open MvPolynomial

def budget (n : ℕ) := 2*(n-3)^2 + (n-3) + 1

structure CData (n : ℕ) where
  a : Fin n → ℚ × ℚ
  hn : 3 ≤ n
  adj : ∀ i, 0 < Cyclic.det (a i) (a (finRotate n i))
  tri : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → Cyclic.tri (a i) (a j) (a k) ≠ 0

variable {n : ℕ}
namespace CData
variable (P : CData n)
abbrev σ (_ : CData n) := finRotate n
def apex : Fin n := ⟨0, by have := P.hn; omega⟩
abbrev L (i : Fin n) := Cyclic.L (P.a i)
abbrev D := Cyclic.Dh P.a
abbrev N := Cyclic.Nh P.σ P.a P.apex
abbrev F (j : Fin 3) := Cyclic.Fh P.σ P.a P.apex j
abbrev m (_ : CData n) := 2*n-4
def Adj (i j : Fin n) := j=P.σ i ∨ i=P.σ j
def Parallel (i j : Fin n) := Cyclic.det (P.a i) (P.a j)=0

theorem ne (i : Fin n) : P.σ i ≠ i := by
  have h : n = (n-3)+3 := by have := P.hn; omega
  generalize n-3 = k at h
  subst n
  exact Cyclic.rotate_ne k i

theorem neighbors (i : Fin n) : P.σ.symm i ≠ P.σ i := by
  have h : n = (n-3)+3 := by have := P.hn; omega
  generalize n-3 = k at h
  subst n
  exact Cyclic.rotate_neighbors_ne k i

theorem nz (i : Fin n) : P.a i ≠ 0 := by
  intro e
  have h := P.adj i
  simp [e, Cyclic.det] at h

theorem coeff (i : Fin n) : Cyclic.lineCoeff P.σ P.a i ≠ 0 := by
  apply Cyclic.lineCoeff_ne
  apply P.tri _ _ _ _ (P.neighbors i).symm (P.ne i)
  intro e
  exact P.ne i (P.σ.symm_apply_eq.mp e).symm

def cross (i j : Fin n) : Fin 3 → ℚ :=
  ![(P.a j).2-(P.a i).2,(P.a i).1-(P.a j).1,Cyclic.det (P.a i) (P.a j)]

theorem eval_cross (i j k : Fin n) :
    eval (P.cross i j) (P.L k) = Cyclic.tri (P.a k) (P.a i) (P.a j) := by
  simp [cross,L,Cyclic.L,Cyclic.tri,Cyclic.det]
  ring

theorem eval_left (i j : Fin n) : eval (P.cross i j) (P.L i) = 0 := by
  rw [P.eval_cross]
  unfold Cyclic.tri Cyclic.det
  ring

theorem eval_right (i j : Fin n) : eval (P.cross i j) (P.L j) = 0 := by
  rw [P.eval_cross]
  unfold Cyclic.tri Cyclic.det
  ring
end CData

structure Reduced (P : CData n) (e : ℕ) (G H : MvPolynomial (Fin 3) ℚ) : Prop where
  le : e ≤ 2
  left : P.F 0 = X 2 ^ e * G
  right : P.F 1 = X 2 ^ e * H
  homG : G.IsHomogeneous (P.m - e)
  homH : H.IsHomogeneous (P.m - e)
  nzG : G ≠ 0
  nzH : H ≠ 0
  cop : IsRelPrime G H
  pos : 0 < P.m - e

end RoundTwo
