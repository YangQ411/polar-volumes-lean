import Wach.BoundPoly
import Wach.BoundGerm
import Wach.R15_LOCAL
noncomputable section
namespace Wach.Frame
open MvPolynomial Length Wach.Bound

variable {K : Type} [Field K] [CharZero K] (P : Frame K 4)
def vec (x : Pt K) : Fin 2 → K := ![x.1,x.2]
omit [Field K] [CharZero K] in
theorem vec_inj : Function.Injective (vec (K := K)) := by
  intro x y h
  exact Prod.ext (congrFun h 0) (congrFun h 1)
def badIdeal (w : Residues K) (i : Fin 6) := Bound.J (P.eqIdeal w) (vec (P.invalidPoint i))

theorem shift_eval (h : P.Proper) (w : Residues K) (x d : Pt K) (z : Fin 2 → K) :
    eval z (tr (vec x) (P.affQuartic w d)) = P.cleared w (x + (z 0,z 1)) d / 2 := by
  change aeval z _ = _
  rw [tr_eval,P.eval_affQuartic h]
  rfl

theorem factor_length (h : P.Proper) (t : P.transverseRows) {w : Residues K}
    (a : active w) {x : Pt K} {m : ℕ} (l : P.localLength w x m) :
    Module.finrank K (Plane K ⧸ Bound.J (P.eqIdeal w) (vec x)) = m := by
  obtain ⟨F,G,ev,hl⟩ := l
  have f : tr (vec x) (P.affQuartic w (1,0)) = C (2 : K)⁻¹ * F := by
    apply MvPolynomial.funext
    intro z
    rw [P.shift_eval h,ev]
    simp [div_eq_mul_inv,mul_comm]
  have g : tr (vec x) (P.affQuartic w (0,1)) = C (2 : K)⁻¹ * G := by
    apply MvPolynomial.funext
    intro z
    rw [P.shift_eval h,ev]
    simp [div_eq_mul_inv,mul_comm]
  let _ := (P.total_length h t a).2.2.2.2.1
  rw [(localEquiv (P.eqIdeal w) (vec x)).toLinearEquiv.finrank_eq]
  have eq : shifted (P.eqIdeal w) (vec x) =
      Ideal.span ({germ K (C (2 : K)⁻¹) * germ K F, germ K (C (2 : K)⁻¹) * germ K G} :
        Set (Germ K)) := by
    simp only [shifted,eqIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,f,g,map_mul]
  rw [eq]
  exact (hl.scale (((isUnit_iff_ne_zero.mpr (by norm_num : (2 : K)⁻¹ ≠ 0)).map
    (C : K →+* Plane K)).map (germ K))).2

theorem bad_rank (h : P.Proper) (t : P.transverseRows) {w : Residues K}
    (a : active w) {m : ℕ} (l : P.allLocal w m) :
    (∑ i, Module.finrank K (Plane K ⧸ P.badIdeal w i)) = 4 + 2*m := by
  have e (i : Fin 6) : Module.finrank K (Plane K ⧸ P.badIdeal w i) = if i.val < 4 then 1 else m := by
    apply P.factor_length h t a
    have v (j : Fin 4) : P.localLength w (P.invalidPoint (j.castLE (by decide))) 1 := by
      rw [P.invalid_vertex h]
      exact (l j).1
    fin_cases i
    · exact v 0
    · exact v 1
    · exact v 2
    · exact v 3
    · exact (l 0).2
    · exact (l 1).2
  simp_rw [e]
  norm_num [Fin.sum_univ_succ]
  omega
end Wach.Frame
