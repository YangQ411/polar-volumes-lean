import Fwd.CoverOverlap
import Fwd.CloseStart
import Fwd.CloseLink

noncomputable section
namespace Fwd
open Sharp RoundTwo.Gen PolarVolumes
open Set
open P2Q (Cstar)
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 550000
variable {m : ℕ} {s : Param m ℤ}
namespace Cover

theorem startSimple (hs : Strict (point s)) : SimplyConnectedSpace ↥(part hs 2) := by
  rw [partTwo]
  exact Start.first (A hs) (B hs) (firstPatch hs).open_source (patch hs (iO m)).open_source
    (aCoord hs) (coord hs (iO m)) (joint hs) (fun _ => rfl) (fun _ => rfl)

theorem addSimple (hs : Strict (point s)) (i : Index m) (h : 0 < i.val) (k : i.val < m+2)
    (old : SimplyConnectedSpace ↥(part hs i.val)) : SimplyConnectedSpace ↥(part hs (i.val+1)) := by
  let _ := P2Q.starPath
  rw [step hs i]
  let e := coord hs i
  let q := middle hs i h k
  let r : C(↥(src hs i),↥(src hs i ∩ part hs i.val)) :=
    ⟨fun x => q.symm (0,⟨1,one_ne_zero⟩,(e x).2.2),by fun_prop⟩
  apply P2Add.attach old (partOpen hs _) (patch hs i).open_source q.symm.pathConnectedSpace e r
  intro x
  change (q (q.symm (0,⟨1,one_ne_zero⟩,(e x).2.2))).2.2 = _
  rw [Homeomorph.apply_symm_apply]

theorem partSimple (hs : Strict (point s)) (n : ℕ) (hn : n ≤ m) :
    SimplyConnectedSpace ↥(part hs (n+2)) := by
  induction n with
  | zero => exact startSimple hs
  | succ n ih =>
    exact addSimple hs ⟨n+2,by omega⟩ (by simp) (by simp; omega) (ih (by omega))

theorem targetSimple (hs : Strict (point s)) : SimplyConnectedSpace ↥(X s) := by
  let _ := P2Q.starPath
  let _ := P2Add.punctured
  let e := coord hs (last m)
  let q := closing hs
  let r : C(↥(src hs (last m)),↥(src hs (last m) ∩ part hs (m+2))) :=
    ⟨fun x => q.symm (⟨(1,0),by simp⟩,(e x).2.2),by fun_prop⟩
  have H : SimplyConnectedSpace ↥(part hs (m+3)) := by
    rw [show part hs (m+3) = _ from step hs (last m)]
    apply P2Add.attach (partSimple hs m le_rfl) (partOpen hs _) (patch hs (last m)).open_source
      q.symm.pathConnectedSpace e r
    intro x
    change (q (q.symm (⟨(1,0),by simp⟩,(e x).2.2))).2 = _
    rw [Homeomorph.apply_symm_apply]
  rw [full] at H
  exact (Homeomorph.Set.univ (X s)).symm.toHomotopyEquiv.simplyConnectedSpace

#check startSimple
#print axioms startSimple
#check addSimple
#print axioms addSimple
#check partSimple
#print axioms partSimple
#check targetSimple
#print axioms targetSimple
end Cover

open Area Transverse Set Analytic Analytic.Patch Analytic.LinkIntegral Comparison Moment
theorem simplyConnected (hs : Strict (Sharp.point s))
    {z : Plane} {S : Solution (interior (body (ray s) z))}
    (c : ChartConclusion (ray s) z S) :
    SimplyConnectedSpace ↥(target (ray s)) ∧ SimplyConnectedSpace ↥(Section.level c.choose) :=
  ⟨Cover.targetSimple hs,CoverLink.simply c (covered hs) (Cover.targetSimple hs)⟩

#check simplyConnected
#print axioms simplyConnected
end Fwd

