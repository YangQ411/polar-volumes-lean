import Wach.BoundSplit
import Wach.BoundDivisor

noncomputable section
namespace Wach
open MvPolynomial Length Frame

namespace Frame
variable {K : Type} [Field K] [CharZero K] (P : Frame K 4)

def boundaryFree (K : Type) [Field K] : MvPolynomial (Fin 5) K :=
  freePoly K * (X 0 - ∑ i : Fin 4, X i.succ)

omit [CharZero K] in
theorem boundaryFree_eval (y : Fin 5 → K) :
    eval y (boundaryFree K) = scalarTest (freeCoords y) *
      ((freeCoords y).1 - ∑ i, (freeCoords y).2 i) := by
  rw [boundaryFree,map_mul,free_eval,map_sub,map_sum]
  simp [freeCoords]

theorem polar_active : active ((1 : K),fun _ => 1) := by
  norm_num [active]

theorem boundaryFree_ne : boundaryFree K ≠ 0 := by
  intro e
  have u := boundaryFree_eval (fun _ => (1:K))
  rw [e,map_zero] at u
  exact mul_ne_zero free_witness (sub_ne_zero.mpr polar_active.2.2) u.symm

omit [CharZero K] in
theorem free_active (y : Fin 5 → K) (hy : eval y (boundaryFree K) ≠ 0) :
    active (freeCoords y) ∧ scalarTest (freeCoords y) ≠ 0 := by
  rw [boundaryFree_eval] at hy
  obtain ⟨s,m⟩ := mul_ne_zero_iff.mp hy
  refine ⟨?_,s⟩
  obtain ⟨q,b⟩ := mul_ne_zero_iff.mp s
  exact ⟨q,fun i => left_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp b i (Finset.mem_univ i)),
    sub_ne_zero.mp m⟩

omit [CharZero K] in
theorem data_active (y : Fin 4 → K) (hy : eval y P.localDataPoly ≠ 0) :
    active (dataWeights y) := by
  rw [P.evalLocal] at hy
  obtain ⟨q,b⟩ := mul_ne_zero_iff.mp hy
  refine ⟨q,fun i => left_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp b i (Finset.mem_univ i)),?_⟩
  intro e
  rw [Fin.sum_univ_four] at e
  apply q
  have a : (dataWeights y).1 = (dataWeights y).2 0 + (dataWeights y).2 2 := resonantWeight y 0
  have c : (dataWeights y).1 = (dataWeights y).2 1 + (dataWeights y).2 3 := resonantWeight y 1
  linear_combination a + c - e

variable [IsAlgClosed K]

theorem polar_budget (h : P.Proper) (t : P.transverseRows) :
    Module.Finite K (P.validAlg (1,fun _ => 1)) ∧
    Module.finrank K (P.validAlg (1,fun _ => 1)) = 4 := by
  obtain ⟨a,b⟩ := P.rank_budget h t polar_active (P.freeActual h t _ free_witness)
  exact ⟨a,by omega⟩

theorem free_budget (h : P.Proper) (t : P.transverseRows) (y : Fin 5 → K)
    (hy : eval y (boundaryFree K) ≠ 0) :
    Module.Finite K (P.validAlg (freeCoords y)) ∧
    Module.finrank K (P.validAlg (freeCoords y)) = 4 := by
  obtain ⟨hw,hs⟩ := free_active y hy
  obtain ⟨a,b⟩ := P.rank_budget h t hw (P.freeActual h t _ hs)
  exact ⟨a,by omega⟩

theorem data_budget (h : P.Proper) (t : P.transverseRows) (y : Fin 4 → K)
    (hy : eval y P.localDataPoly ≠ 0) :
    Module.Finite K (P.validAlg (dataWeights y)) ∧
    Module.finrank K (P.validAlg (dataWeights y)) = 2 := by
  obtain ⟨a,b⟩ := P.rank_budget h t (P.data_active y hy) (P.dataActual h t y hy)
  exact ⟨a,by omega⟩

def BoundaryResult (w : Residues K) : Prop :=
  (∀ d, (P.quartic w d).IsHomogeneous 4 ∧
    ∀ x : Fin 2 → K, aeval x (P.affQuartic w d) = P.cleared w (x 0,x 1) d / 2) ∧
  (∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x (P.quartic w (1,0)) = 0 →
    aeval x (P.quartic w (0,1)) = 0 → x = 0) ∧
  ((P.affQuartic w (1,0)).totalDegree = 4 ∧ (P.affQuartic w (0,1)).totalDegree = 4 ∧
    IsRelPrime (Bound.Affine.leading (P.quartic w (1,0))) (Bound.Affine.leading (P.quartic w (0,1))) ∧
    IsRelPrime (P.quartic w (1,0)) (P.quartic w (0,1)) ∧
    Module.Finite K (Plane K ⧸ P.eqIdeal w) ∧ Module.finrank K (Plane K ⧸ P.eqIdeal w) = 16) ∧
  IsRelPrime (P.affQuartic w (1,0)) (P.affQuartic w (0,1)) ∧
  Function.Injective P.invalidPoint ∧
  (∀ x : Pt K, (¬ P.Valid x) ∧ (∀ d, P.cleared w x d = 0) ↔ ∃ i, P.invalidPoint i = x) ∧
  (∀ x : Fin 2 → K, aeval x P.removePoly = P.A (x 0,x 1) * P.D (x 0,x 1)) ∧
  (∀ p : Plane K, algebraMap (Plane K ⧸ P.eqIdeal w) (P.validAlg w) (Ideal.Quotient.mk _ p) = 0 ↔
    ∃ n : ℕ, P.removePoly^n * p ∈ P.eqIdeal w) ∧
  Function.Bijective (P.splitMap w) ∧
  (∀ i, Nonempty ((Plane K ⧸ P.badIdeal w i) ≃ₐ[K]
    (Germ K ⧸ Bound.shifted (P.eqIdeal w) (vec (P.invalidPoint i))))) ∧
  ∀ m : ℕ, P.allLocal w m →
    Module.Finite K (P.validAlg w) ∧ 16 = 4 + 2*m + Module.finrank K (P.validAlg w)

theorem boundary_result (h : P.Proper) (t : P.transverseRows) {w : Residues K} (a : active w) :
    P.BoundaryResult w := by
  let _ := (P.total_length h t a).2.2.2.2.1
  have g := P.total_length h t a
  have cop := Bound.Affine.affine_coprime (by decide : 0 < 4)
    (P.quartic_hom w (1,0)) (P.quartic_hom w (0,1)) g.1 g.2.1 g.2.2.2.1
  exact ⟨fun d => ⟨P.quartic_hom w d,P.eval_affQuartic h w d⟩,P.infinity h t a,
    g,cop,P.invalid_injective h t,P.invalid_support h t a,P.eval_remove h,
    P.saturated w,P.split_bijective h t a,fun _ => ⟨Bound.localEquiv _ _⟩,
    fun _ => P.rank_budget h t a⟩

end Frame

/-- Work over the counting field. The active condition excludes zero residues
and the zero Euler coefficient. The statistical and independent opens are distinct. -/
theorem R15_BOUNDARY {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (P : Frame K 4) (h : P.Proper) (t : P.transverseRows) :
    (∀ w, active w → P.BoundaryResult w) ∧
    (P.BoundaryResult (1,fun _ => 1) ∧ Module.Finite K (P.validAlg (1,fun _ => 1)) ∧
      Module.finrank K (P.validAlg (1,fun _ => 1)) = 4) ∧
    boundaryFree K ≠ 0 ∧
    (∀ y, eval y (boundaryFree K) ≠ 0 → P.BoundaryResult (freeCoords y) ∧
      Module.Finite K (P.validAlg (freeCoords y)) ∧ Module.finrank K (P.validAlg (freeCoords y)) = 4) ∧
    P.localDataPoly ≠ 0 ∧
    (∀ y, eval y P.localDataPoly ≠ 0 → P.BoundaryResult (dataWeights y) ∧
      Module.Finite K (P.validAlg (dataWeights y)) ∧ Module.finrank K (P.validAlg (dataWeights y)) = 2) :=
  ⟨fun _ => P.boundary_result h t,
    ⟨P.boundary_result h t polar_active,P.polar_budget h t⟩,boundaryFree_ne,
    fun y hy => ⟨P.boundary_result h t (free_active y hy).1,P.free_budget h t y hy⟩,
    P.localPoly_ne h t,fun y hy => ⟨P.boundary_result h t (P.data_active y hy),P.data_budget h t y hy⟩⟩

end Wach
