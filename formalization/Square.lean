import Chains
import Rect
open P2Chains P2Rect CategoryTheory
open scoped Simplicial
noncomputable section
namespace P2Square
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

/-- A horizontal/vertical cocycle on all squares differs from
    its restriction to the axes by a vertex coboundary. -/
theorem square {A B X Y G : Type} [AddCommGroup G]
    (s t : A → X) (u v : B → Y) (x : X) (y : Y)
    (p : X → A) (hp : ∀ i, s (p i) = x ∧ t (p i) = i)
    (q : Y → B) (hq : ∀ j, u (q j) = y ∧ v (q j) = j)
    (L : A → Y → G) (R' : X → B → G)
    (comm : ∀ a b, L a (u b) + R' (t a) b = R' (s a) b + L a (v b)) :
    ∃ c : X → Y → G, ∀ a b, L a (u b) + R' (t a) b =
      L a y + R' x b + (c (t a) (v b) - c (s a) (u b)) := by
  let c := fun i j => L (p i) j - L (p i) y
  have alt (i : X) (j : Y) : c i j = R' i (q j) - R' x (q j) := by
    have e := comm (p i) (q j)
    rw [(hp i).1,(hp i).2,(hq j).1,(hq j).2] at e
    unfold c
    rw [sub_eq_sub_iff_add_eq_add]
    exact (add_comm _ _).trans e.symm |>.trans (add_comm _ _)
  refine ⟨c,fun a b => ?_⟩
  have e := comm a (q (u b))
  rw [(hq _).1,(hq _).2] at e
  have d := comm (p (t a)) b
  rw [(hp _).1,(hp _).2] at d
  have r : L a (u b) = L a y + c (t a) (u b) - c (s a) (u b) := by
    rw [alt,alt]
    calc
      _ = L a y + R' (t a) (q (u b)) - R' (s a) (q (u b)) := by rw [e]; abel
      _ = _ := by abel
  have r' : R' (t a) b = R' x b + c (t a) (v b) - c (t a) (u b) := by
    unfold c
    calc
      _ = R' x b + L (p (t a)) (v b) - L (p (t a)) (u b) := by rw [← d]; abel
      _ = _ := by abel
  rw [r,r']
  abel

open P2T
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def left (y : Y) : C(X × Y, X × Y) := ⟨fun p => (p.1,y),by fun_prop⟩
def right (x : X) : C(X × Y, X × Y) := ⟨fun p => (x,p.2),by fun_prop⟩
def vertex (x : X) : S X _⦋0⦌ := ⟨TopCat.ofHom (ContinuousMap.const _ x)⟩
def fst {n : ℕ} (a : S (X × Y) _⦋n⦌) : S X _⦋n⦌ :=
  ⟨TopCat.ofHom (ContinuousMap.fst.comp a.down.hom)⟩
def snd {n : ℕ} (a : S (X × Y) _⦋n⦌) : S Y _⦋n⦌ :=
  ⟨TopCat.ofHom (ContinuousMap.snd.comp a.down.hom)⟩

theorem split [PathConnectedSpace X] [PathConnectedSpace Y] (x : X) (y : Y) :
    𝟙 (H 1 (X × Y)) = push 1 (left (X := X) y) + push 1 (right (Y := Y) x) := by
  choose p hp using fun i => P2Rect.join (vertex x) i
  choose q hq using fun j => P2Rect.join (vertex y) j
  obtain ⟨c, hc⟩ := square ((S X).δ 1) ((S X).δ 0) ((S Y).δ 1) ((S Y).δ 0)
    (vertex x) (vertex y) p hp q hq
    (fun a j => edge (pair a ((S Y).σ 0 j)))
    (fun i b => edge (pair ((S X).σ 0 i) b))
    (fun a b => (rect edge tri a b).1.symm.trans (rect edge tri a b).2)
  apply bounds (TopCat.toSSet.map (TopCat.ofHom (left (X := X) y)))
    (TopCat.toSSet.map (TopCat.ofHom (right (Y := Y) x))) (fun a => c (fst a) (snd a))
  intro a
  exact (rect edge tri (fst a) (snd a)).1.trans (hc (fst a) (snd a))

#check square
#print axioms square
#check left
#print axioms left
#check right
#print axioms right
#check vertex
#print axioms vertex
#check fst
#print axioms fst
#check snd
#print axioms snd
#check split
#print axioms split
end P2Square
