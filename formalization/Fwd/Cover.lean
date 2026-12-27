import Fwd.Atlas
import QAttach

noncomputable section
namespace Fwd.Cover
open Sharp RoundTwo.Gen PolarVolumes PolarVolumes.Analytic PolarVolumes.Toric
open Set
open P2Q (Cstar)
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 30000
set_option synthInstance.maxHeartbeats 400000
variable {m : ℕ} {s : Param m ℤ}

abbrev X (s : Param m ℤ) := Moment.target (ray s)
abbrev src (hs : Strict (point s)) (i : Index m) : Set (X s) := (patch hs i).source
def coord (hs : Strict (point s)) (i : Index m) : src hs i ≃ₜ ℂ × ℂ × Cstar :=
  (patch hs i).chart.toHomeomorphSourceTarget.trans P2Q.cyl

theorem srcFace (hs : Strict (point s)) (i : Index m) (x : X s) :
    x ∈ src hs i ↔ Analytic.face x ⊆ {i,σ m i} := by
  let P := patch hs i
  refine ⟨P.face_subset x, fun h hx => ?_⟩
  obtain ⟨k,hk,hpos⟩ := (Patch.vanishes_iff (covered hs) x P.w).mp hx
  change 0 < ev (ray s k) (cross (ray s P.i) (ray s P.j)) at hpos
  have he : k = P.i ∨ k = P.j := h hk
  rcases he with h₁ | h₂
  · rw [h₁,ev_left] at hpos
    exact lt_irrefl _ hpos
  · rw [h₂,ev_right] at hpos
    exact lt_irrefl _ hpos

theorem nextVal (i : Index m) (h : i.val < m+2) :
    (σ m i).val = i.val+1 := by
  change (finRotate (m+3) i).val = _
  rw [coe_finRotate]
  split
  · next e => simp [e] at h
  · rfl

theorem co (m : ℕ) : σ m (iC m) = iO m := by
  apply Fin.ext
  rw [nextVal _ (by simp [iC])]
  rfl

theorem ox (m : ℕ) : σ m (iO m) = iX m := by
  apply Fin.ext
  rw [nextVal _ (by simp [iO])]
  rfl

/-- Change only the integral completion in the first chart. This
chooses coordinates whose first character is exactly the third of OX. -/
def firstPatch (hs : Strict (point s)) : Patch (ray s) where
  i := iC m
  j := iO m
  c := (1,0,0)
  hd := by rw [(anchored s).1,(anchored s).2.1]; decide
  hp k h h' := by
    rw [← co,turns]
    exact hs _ _ h (by rwa [co])
  hc := rfl
  hv := heightOne s

theorem firstSource (hs : Strict (point s)) : (firstPatch hs).source = src hs (iC m) := by
  ext x
  change x.val (firstPatch hs).w ≠ 0 ↔ x.val (patch hs (iC m)).w ≠ 0
  have e : (firstPatch hs).w = (patch hs (iC m)).w := by
    apply Subtype.ext
    change cross (ray s (iC m)) (ray s (iO m)) = cross (ray s (iC m)) (ray s (σ m (iC m)))
    rw [co]
  rw [e]

abbrev A (hs : Strict (point s)) : Set (X s) := (firstPatch hs).source
abbrev B (hs : Strict (point s)) := src hs (iO m)

def aCoord (hs : Strict (point s)) : A hs ≃ₜ ℂ × ℂ × Cstar :=
  (firstPatch hs).chart.toHomeomorphSourceTarget.trans P2Q.cyl

theorem lattice (hs : Strict (point s)) :
    (firstPatch hs).f (patch hs (iO m)).w = (1,0,0) := by
  let v := cross (ray s (iO m)) (ray s (σ m (iO m)))
  change ((ev (ray s (iC m)) v).toNat,(ev (ray s (iO m)) v).toNat,ev (1,0,0) v) = _
  unfold v
  rw [ox,(anchored s).1,(anchored s).2.1,(anchored s).2.2]
  decide

theorem character (hs : Strict (point s)) (p : ℂ × ℂ × Cstar) :
    ((aCoord hs).symm p).val.val (patch hs (iO m)).w = p.1 := by
  let z : W := ![p.1,p.2.1,p.2.2.val]
  change ((firstPatch hs).write z).val (patch hs (iO m)).w = _
  rw [(firstPatch hs).write_val z p.2.2.property, Patch.monomial,lattice,coeff]
  simp [z]

def joint (hs : Strict (point s)) : ↥(A hs ∩ B hs) ≃ₜ ℂ × Cstar × Cstar where
  toFun x := ((aCoord hs ⟨x.val,x.property.1⟩).2.1,
    (aCoord hs ⟨x.val,x.property.1⟩).2.2,(coord hs (iO m) ⟨x.val,x.property.2⟩).2.2)
  invFun q := ⟨((aCoord hs).symm (q.2.2.val,q.1,q.2.1)).val,
    ((aCoord hs).symm (q.2.2.val,q.1,q.2.1)).property,by
      change ((aCoord hs).symm (q.2.2.val,q.1,q.2.1)).val.val (patch hs (iO m)).w ≠ 0
      rw [character]; exact q.2.2.property⟩
  left_inv x := by
    let p := aCoord hs ⟨x.val,x.property.1⟩
    have h : (coord hs (iO m) ⟨x.val,x.property.2⟩).2.2.val = p.1 := by
      rw [← character hs p, show (aCoord hs).symm p = ⟨x.val,x.property.1⟩ from
        (aCoord hs).symm_apply_apply _]
      rfl
    apply Subtype.ext
    change ((aCoord hs).symm ((coord hs (iO m) ⟨x.val,x.property.2⟩).2.2.val,p.2.1,p.2.2)).val = x.val
    rw [h]
    exact congrArg Subtype.val ((aCoord hs).symm_apply_apply ⟨x.val,x.property.1⟩)
  right_inv q := by
    apply Prod.ext
    · change (aCoord hs ((aCoord hs).symm (q.2.2.val,q.1,q.2.1))).2.1 = q.1
      rw [Homeomorph.apply_symm_apply]
    apply Prod.ext
    · change (aCoord hs ((aCoord hs).symm (q.2.2.val,q.1,q.2.1))).2.2 = q.2.1
      rw [Homeomorph.apply_symm_apply]
    · apply Subtype.ext
      exact character hs (q.2.2.val,q.1,q.2.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def part (hs : Strict (point s)) (n : ℕ) : Set (X s) :=
  {x | ∃ i : Index m, i.val < n ∧ x ∈ src hs i}

theorem partOpen (hs : Strict (point s)) (n : ℕ) : IsOpen (part hs n) := by
  have e : part hs n = ⋃ i : Index m, ⋃ (_ : i.val < n), src hs i := by
    ext x
    simp [part]
  rw [e]
  exact isOpen_iUnion fun i => isOpen_iUnion fun _ => (patch hs i).open_source

theorem partTwo (hs : Strict (point s)) : part hs 2 = A hs ∪ B hs := by
  unfold A
  rw [firstSource]
  ext x
  constructor
  · rintro ⟨i,hi,h⟩
    have e : i = iC m ∨ i = iO m := by simp only [iC,iO,Fin.ext_iff]; omega
    rcases e with rfl|rfl
    · left; exact h
    · right; exact h
  · rintro (h|h)
    · exact ⟨iC m,by simp [iC],h⟩
    · exact ⟨iO m,by simp [iO],h⟩

theorem step (hs : Strict (point s)) (i : Index m) :
    part hs (i.val+1) = part hs i.val ∪ src hs i := by
  ext x
  constructor
  · rintro ⟨j,hj,h⟩
    by_cases e : j = i
    · right; exact e ▸ h
    · left; exact ⟨j,lt_of_le_of_ne (Nat.le_of_lt_succ hj) (fun he => e (Fin.ext he)),h⟩
  · rintro (⟨j,hj,h⟩|h)
    · exact ⟨j,Nat.lt_succ_of_lt hj,h⟩
    · exact ⟨i,Nat.lt_succ_self _,h⟩

theorem full (hs : Strict (point s)) : part hs (m+3) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,hi⟩ := (atlas hs).2.1 x
  exact ⟨i,i.isLt,hi⟩

#check X
#print axioms X
#check src
#print axioms src
#check coord
#print axioms coord
#check srcFace
#print axioms srcFace
#check nextVal
#print axioms nextVal
#check co
#print axioms co
#check ox
#print axioms ox
#check firstPatch
#print axioms firstPatch
#check firstSource
#print axioms firstSource
#check A
#print axioms A
#check B
#print axioms B
#check aCoord
#print axioms aCoord
#check lattice
#print axioms lattice
#check character
#print axioms character
#check joint
#print axioms joint
#check part
#print axioms part
#check partOpen
#print axioms partOpen
#check partTwo
#print axioms partTwo
#check step
#print axioms step
#check full
#print axioms full
end Fwd.Cover

