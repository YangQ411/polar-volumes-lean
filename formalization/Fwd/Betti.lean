import Fwd.CoverOverlap
import Fwd.CloseLink
import Fwd.SmallStep

noncomputable section
namespace Fwd
open Sharp RoundTwo.Gen PolarVolumes
open P2T Set CategoryTheory
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 550000
variable {m : ℕ} {s : Param m ℤ}
namespace Cover

theorem startBetti (hs : Strict (point s)) :
    P2Link.betti ↥(part hs 2) 0 ∧ Subsingleton (H 1 ↥(part hs 2)) := by
  rw [partTwo]
  exact Step.first (A hs) (B hs) (firstPatch hs).open_source (patch hs (iO m)).open_source
    (aCoord hs) (coord hs (iO m)) (joint hs) (fun _ => rfl) (fun _ => rfl)

theorem factorsZero (hs : Strict (point s)) (i : Index m) (h : 0 < i.val) (k : i.val < m+2) :
    push 2 (Step.inB (src hs i) (part hs i.val)) = 0 := by
  let f := Small.incl (factor hs i h k)
  let g := Small.incl (earlier hs i h)
  have e : push 2 f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Step.patchSub (coord hs (pred i h))).elim _ _
  change push 2 (g.comp f) = 0
  rw [compose,e]
  simp

theorem addBetti (hs : Strict (point s)) (i : Index m) (h : 0 < i.val) (k : i.val < m+2)
    {n : ℕ} (old : P2Link.betti ↥(part hs i.val) n ∧ Subsingleton (H 1 ↥(part hs i.val))) :
    P2Link.betti ↥(part hs (i.val+1)) (n+1) ∧ Subsingleton (H 1 ↥(part hs (i.val+1))) := by
  rw [step hs i]
  exact Step.attach _ _ (patch hs i).open_source (partOpen hs _) (coord hs i)
    (middle hs i h k) (fun _ => rfl) (factorsZero hs i h k) old

theorem partBetti (hs : Strict (point s)) (n : ℕ) (hn : n ≤ m) :
    P2Link.betti ↥(part hs (n+2)) n ∧ Subsingleton (H 1 ↥(part hs (n+2))) := by
  induction n with
  | zero => exact startBetti hs
  | succ n ih =>
    exact addBetti hs ⟨n+2,by omega⟩ (by simp) (by simp; omega) (ih (by omega))

theorem targetBetti (hs : Strict (point s)) : P2Link.betti ↥(X s) m := by
  have H : P2Link.betti ↥(part hs (m+3)) m := by
    rw [show part hs (m+3) = _ from step hs (last m)]
    exact Step.close _ _ (patch hs (last m)).open_source (partOpen hs (m+2))
      (coord hs (last m)) (closing hs) (fun _ => rfl) (partBetti hs m le_rfl).1
  rw [full] at H
  let e := Close.homeo 2 (Homeomorph.Set.univ (X s))
  have := H.1
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, e.finrank_eq.symm.trans H.2⟩

#check startBetti
#print axioms startBetti
#check factorsZero
#print axioms factorsZero
#check addBetti
#print axioms addBetti
#check partBetti
#print axioms partBetti
#check targetBetti
#print axioms targetBetti
end Cover

open Area Transverse Set Analytic Analytic.Patch Analytic.LinkIntegral Comparison Moment
theorem betti (hs : Strict (Sharp.point s))
    {z : Plane} {S : Solution (interior (body (ray s) z))}
    (c : ChartConclusion (ray s) z S) :
    P2Link.betti ↥(target (ray s)) m ∧ P2Link.betti ↥(Section.level c.choose) m :=
  ⟨Cover.targetBetti hs,(CoverLink.transport c (covered hs) m).mp (Cover.targetBetti hs)⟩

#check betti
#print axioms betti
end Fwd

