import Extremal.TopHom
noncomputable section
namespace Extremal
open Set CategoryTheory P2T P2Q Fwd
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 2600

open P2B Fwd.Step
variable {Y : Type} [TopologicalSpace Y]

def bBound (X : Type) [TopologicalSpace X] (k : ℕ) : Prop :=
  FiniteDimensional ℚ (H 2 X) ∧ Module.finrank ℚ (H 2 X) ≤ k

theorem bBound_univ {k : ℕ} (h : P2Link.betti Y k) : bBound (univ : Set Y) k := by
  let e := Close.homeo 2 (Homeomorph.Set.univ Y)
  let _ := h.1
  exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    (e.finrank_eq.trans h.2).le⟩

theorem bBound_open {k : ℕ} (A B : Set Y) (ha : IsOpen A) (hb : IsOpen B)
    (z : Subsingleton (H 2 ↥(A ∩ B))) (h : bBound ↥(A ∪ B) k) : bBound A k := by
  obtain ⟨δ,_,_,hp⟩ := Small.openCover A B ha hb 1
  have inj : Function.Injective (push 2 (j A B)).hom := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have hy : (x,(0 : H 2 B)) ∈ LinearMap.ker (Small.total 2 (j A B) (Step.k A B)) := by
      change (push 2 (j A B)).hom x + (push 2 (Step.k A B)).hom 0 = 0
      rw [map_zero,add_zero]
      exact hx
    rw [← hp 2] at hy
    obtain ⟨u,hu⟩ := hy
    have ez : (push 2 (inA A B)).hom u = x := congrArg Prod.fst hu
    rw [z.elim u 0,map_zero] at ez
    exact ez.symm
  let _ := h.1
  exact ⟨Module.Finite.of_injective _ inj,(LinearMap.finrank_le_finrank_of_injective inj).trans h.2⟩

section
variable {J : Type} [Fintype J] {X : Type} [TopologicalSpace X]
def loops (L : J → C(Circle,X)) (z : H 1 Circle) : (J → ℚ) →ₗ[ℚ] H 1 X where
  toFun a := ∑ i, a i • (push 1 (L i)).hom z
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a b := by simp [Finset.smul_sum,mul_smul]

theorem loops_detect (L : J → C(Circle,X)) (z : H 1 Circle) (hz : z ≠ 0)
    (D : J → C(X,Circle)) (diag : ∀ i, (D i).comp (L i) = ContinuousMap.id Circle)
    (off : ∀ i j, i ≠ j → ∃ c, (D i).comp (L j) = ContinuousMap.const Circle c) :
    Function.Injective (loops L z) := by
  classical
  have eval (i : J) (a : J → ℚ) :
      (push 1 (D i)).hom (loops L z a) = a i • z := by
    change (push 1 (D i)).hom (∑ j, a j • (push 1 (L j)).hom z) = _
    rw [map_sum,Finset.sum_eq_single i]
    · rw [map_smul]
      change a i • (push 1 (L i) ≫ push 1 (D i)).hom z = _
      rw [← compose,diag,unitMap]
      rfl
    · intro j _ ne
      obtain ⟨c,hc⟩ := off i j ne.symm
      rw [map_smul]
      change a j • (push 1 (L j) ≫ push 1 (D i)).hom z = _
      rw [← compose,hc,constMap one_ne_zero]
      simp
    · simp
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro a ha
  have e : loops L z a = 0 := ha
  change a = 0
  funext i
  have hi := eval i a
  rw [e,map_zero] at hi
  exact (smul_eq_zero.mp hi.symm).resolve_right hz

theorem meridian_rank {k : ℕ} (A B : Set Y) (ha : IsOpen A) (hb : IsOpen B)
    (h : bBound ↥(A ∪ B) k)
    (L : J → C(Circle,↥(A ∩ B))) (D : J → C(↥(A ∩ B),Circle))
    (diag : ∀ i, (D i).comp (L i) = ContinuousMap.id Circle)
    (off : ∀ i j, i ≠ j → ∃ c, (D i).comp (L j) = ContinuousMap.const Circle c)
    (w : J → C(Circle,T)) (orb : C(T,A))
    (left : ∀ i, push 1 ((inA A B).comp (L i)) = push 1 ((orb).comp (w i)))
    (right : ∀ i, push 1 ((inB A B).comp (L i)) = 0) :
    Fintype.card J ≤ k + 3 := by
  obtain ⟨δ,_,hr,_⟩ := Small.openCover A B ha hb 1
  let _ := hCircle.1
  let _ := hTorus.1
  let _ := h.1
  obtain ⟨z,hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℚ (H 1 Circle) by rw [hCircle.2]; exact one_pos)
  have inj := loops_detect L z hz D diag off
  have into (a) (ha' : a ∈ LinearMap.ker (loops w z)) : loops L z a ∈ δ.range := by
    rw [hr]
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · have e : (push 1 (inA A B)).hom (loops L z a) = (push 1 orb).hom (loops w z a) := by
        change (push 1 (inA A B)).hom (∑ i, a i • (push 1 (L i)).hom z) =
          (push 1 orb).hom (∑ i, a i • (push 1 (w i)).hom z)
        rw [map_sum,map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul,map_smul]
        change a i • (push 1 (L i) ≫ push 1 (inA A B)).hom z =
          a i • (push 1 (w i) ≫ push 1 orb).hom z
        rw [← compose,← compose,left i]
      rw [LinearMap.mem_ker.mp ha',map_zero] at e
      exact e
    · change -((push 1 (inB A B)).hom (∑ i, a i • (push 1 (L i)).hom z)) = 0
      rw [neg_eq_zero,map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul]
      change a i • (push 1 (L i) ≫ push 1 (inB A B)).hom z = _
      rw [← compose,right i]
      simp
  let tr := ((loops L z).comp (loops w z).ker.subtype).codRestrict δ.range (fun x => into _ x.property)
  have ti : Function.Injective tr := fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  have b₁ := (LinearMap.finrank_le_finrank_of_injective ti).trans (δ.finrank_range_le.trans h.2)
  have b₂ := (loops w z).range.finrank_le
  rw [hTorus.2] at b₂
  have e := (loops w z).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at e
  omega
end

end Extremal
#print axioms Extremal.bBound_open
#print axioms Extremal.meridian_rank
