import Maps
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

open CategoryTheory
open scoped Simplicial
noncomputable section
namespace P2Rect

abbrev S (X : Type) [TopologicalSpace X] := TopCat.toSSet.obj (TopCat.of X)
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def pair {n : ℕ} (x : S X _⦋n⦌) (y : S Y _⦋n⦌) : S (X × Y) _⦋n⦌ :=
  ⟨TopCat.ofHom (x.down.hom.prodMk y.down.hom)⟩

theorem δ_pair {n : ℕ} (i : Fin (n+2)) (x : S X _⦋n+1⦌) (y : S Y _⦋n+1⦌) :
    (S (X × Y)).δ i (pair x y) = pair ((S X).δ i x) ((S Y).δ i y) := rfl

theorem rect {G : Type} [AddCommGroup G] (F : S (X × Y) _⦋1⦌ → G)
    (tri : ∀ t : S (X × Y) _⦋2⦌, F ((S (X × Y)).δ 1 t) =
      F ((S (X × Y)).δ 2 t) + F ((S (X × Y)).δ 0 t))
    (a : S X _⦋1⦌) (b : S Y _⦋1⦌) :
    F (pair a b) = F (pair a ((S Y).σ 0 ((S Y).δ 1 b))) +
      F (pair ((S X).σ 0 ((S X).δ 0 a)) b) ∧
    F (pair a b) = F (pair ((S X).σ 0 ((S X).δ 1 a)) b) +
      F (pair a ((S Y).σ 0 ((S Y).δ 0 b))) := by
  have faces (K : SSet.{0}) (c : K _⦋1⦌) :
      K.δ 0 (K.σ 0 c) = c ∧ K.δ 1 (K.σ 0 c) = c ∧
      K.δ 2 (K.σ 0 c) = K.σ 0 (K.δ 1 c) ∧ K.δ 0 (K.σ 1 c) = K.σ 0 (K.δ 0 c) ∧
      K.δ 1 (K.σ 1 c) = c ∧ K.δ 2 (K.σ 1 c) = c :=
    ⟨SSet.δ_comp_σ_self_apply 0 c, SSet.δ_comp_σ_succ_apply 0 c,
     SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) c,
     SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) c,
     SSet.δ_comp_σ_self_apply 1 c, SSet.δ_comp_σ_succ_apply 1 c⟩
  obtain ⟨a00,a10,a20,a01,a11,a21⟩ := faces (S X) a
  obtain ⟨b00,b10,b20,b01,b11,b21⟩ := faces (S Y) b
  constructor
  · simpa only [δ_pair,a01,a11,a21,b00,b10,b20] using
      tri (pair ((S X).σ 1 a) ((S Y).σ 0 b))
  · simpa only [δ_pair,a00,a10,a20,b01,b11,b21] using
      tri (pair ((S X).σ 0 a) ((S Y).σ 1 b))

theorem join [PathConnectedSpace X] (x y : S X _⦋0⦌) :
    ∃ a : S X _⦋1⦌, (S X).δ 1 a = x ∧ (S X).δ 0 a = y := by
  let p := PathConnectedSpace.somePath (TopCat.toSSetObj₀Equiv x) (TopCat.toSSetObj₀Equiv y)
  let q := TopCat.pathEquiv.symm p
  refine ⟨TopCat.toSSetObj₁Equiv.symm q.hom, ?_, ?_⟩
  · rw [TopCat.δ_one_toSSetObj₁Equiv.symm, q.hom₀, Equiv.symm_apply_apply]
  · rw [TopCat.δ_zero_toSSetObj₁Equiv.symm, q.hom₁, Equiv.symm_apply_apply]

#check S
#print axioms S
#check pair
#print axioms pair
#check δ_pair
#print axioms δ_pair
#check rect
#print axioms rect
#check join
#print axioms join
end P2Rect
