import Wach.LengthOpen
import Wach.LengthPair
noncomputable section
namespace Wach
open Length MvPolynomial

variable {K : Type*} [Field K]
namespace Length.System

theorem map_gu {R B : Type*} [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]
    (S : Length.System K) (φ : R →ₐ[K] B) (x y : R) :
    φ (S.gu x y) = S.gu (φ x) (φ y) := by
  simp [gu,N,D',B₁,T,W]

theorem map_gv {R B : Type*} [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]
    (S : Length.System K) (φ : R →ₐ[K] B) (x y : R) :
    φ (S.gv x y) = S.gv (φ x) (φ y) := by
  simp [gv,N,D',B₂,T,W]

end Length.System
namespace Frame
variable (P : Frame K 4)

/-- Original Cartesian equations on the translated affine plane centered at x. -/
def localLength (w : Residues K) (x : Pt K) (n : ℕ) : Prop :=
  ∃ F G : Plane K,
    (∀ z : Fin 2 → K, ∀ d : Pt K,
      P.cleared w (x + (z 0,z 1)) d = eval z F*d.1 + eval z G*d.2) ∧
    HasLength K (germ K F) (germ K G) n

def lin (i : Fin 4) : Plane K := C (P.w i).1*X 0+C (P.w i).2*X 1

def locMap (K : Type*) [Field K] : Plane K →ₐ[K] Germ K :=
  IsScalarTower.toAlgHom K (Plane K) (Germ K)

theorem lin_origin {i j : Fin 4} (hd : det (P.w i) (P.w j) ≠ 0) :
    Origin (residue K) (germ K (P.lin i)) (germ K (P.lin j)) := by
  let m := algebraMap K (Germ K)
  have e (k) : germ K (P.lin k) = m (P.w k).1*germ K (X 0)+m (P.w k).2*germ K (X 1) := by
    change locMap K (algebraMap K (Plane K) (P.w k).1*X 0+
      algebraMap K (Plane K) (P.w k).2*X 1) = _
    rw [map_add,map_mul,map_mul,AlgHom.commutes,AlgHom.commutes]
    rfl
  apply (origin K).change _ _ _ _ (e i) (e j)
  simpa [m,det] using hd

theorem eval_lin (z : Fin 2 → K) (x : Pt K) (i : Fin 4) (a : P.slack x i = 0) :
    P.slack (x+(z 0,z 1)) i = eval z (P.lin i) := by
  simp [lin,slack,dot]
  unfold slack dot at a
  linear_combination a

theorem actual [CharZero K] (h : P.Proper) (w : Residues K)
    {i j k : Fin 4} (ho : Ordered i j k) (hd : det (P.w i) (P.w j) ≠ 0)
    (n : ℕ) (x : Pt K) (a : P.slack x i = 0) (b : P.slack x j = 0)
    (hl : HasLength K
      ((P.localPair w i j k).gu (germ K (P.lin i)) (germ K (P.lin j)))
      ((P.localPair w i j k).gv (germ K (P.lin i)) (germ K (P.lin j))) n) :
    P.localLength w x n := by
  let S := P.localPair w i j k
  let U := S.gu (P.lin i) (P.lin j)
  let V := S.gv (P.lin i) (P.lin j)
  refine ⟨algebraMap K (Plane K) (P.w i).1*U+algebraMap K (Plane K) (P.w j).1*V,
    algebraMap K (Plane K) (P.w i).2*U+algebraMap K (Plane K) (P.w j).2*V,?_,?_⟩
  · intro z d
    have e := P.chart_eq h w ho hd (P.slack (x+(z 0,z 1)) i) (P.slack (x+(z 0,z 1)) j) d
    dsimp only at e
    rw [P.inv_slack hd,P.eval_lin z x i a,P.eval_lin z x j b] at e
    rw [e]
    change S.gu (aeval z (P.lin i)) (aeval z (P.lin j)) * dot (P.w i) d +
      S.gv (aeval z (P.lin i)) (aeval z (P.lin j)) * dot (P.w j) d =
      aeval z _ * d.1 + aeval z _ * d.2
    rw [← S.map_gu, ← S.map_gv]
    simp only [U,V,map_add,map_mul,AlgHom.commutes,dot]
    simp
    ring
  · let m := algebraMap K (Germ K)
    have hl' : HasLength K (locMap K U) (locMap K V) n := by
      rw [show locMap K U = _ from S.map_gu (locMap K) (P.lin i) (P.lin j),
        show locMap K V = _ from S.map_gv (locMap K) (P.lin i) (P.lin j)]
      exact hl
    apply hl'.congr
    symm
    apply changeGenerators (m (P.w i).1) (m (P.w j).1) (m (P.w i).2) (m (P.w j).2)
    · change locMap K _ = _
      rw [map_add,map_mul,map_mul,AlgHom.commutes,AlgHom.commutes]
    · change locMap K _ = _
      rw [map_add,map_mul,map_mul,AlgHom.commutes,AlgHom.commutes]
    · apply (origin K).units
      unfold det at hd
      simpa [m,mul_comm] using hd

end Frame
end Wach