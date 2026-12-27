import Fwd.SmallStep

open P2Q P2T P2Link P2Union PolarVolumes.Plus.Quadratic
noncomputable section
namespace Fwd
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

theorem firstQ : betti U 0 ∧ Subsingleton (H 1 U) := by
  obtain ⟨_,_,_,fd,r,e,h⟩ := initial
  exact ⟨⟨fd,r⟩,(Step.first A B opens.1 opens.2.1 aCoord bCoord e
    (fun x => (h x).1) (fun x => (h x).2)).2⟩

theorem middleQ : betti ↥(U ∪ Mid) 1 ∧ Subsingleton (H 1 ↥(U ∪ Mid)) :=
  Step.attach Mid U (patch 1).open_source (opens.1.union opens.2.1)
    midCoord midOverlap midProjection (middleOverlapZero (n := 2) (by decide)) firstQ

theorem closingQ : betti ↥(U ∪ Mid ∪ Last) 1 :=
  Step.close Last (U ∪ Mid) (patch 2).open_source
    ((opens.1.union opens.2.1).union (patch 1).open_source)
    lastCoord lastOverlap lastProjection middleQ.1

theorem toAll {Y : Type} [TopologicalSpace Y] {n : ℕ} (h : betti ↥(Set.univ : Set Y) n) :
    betti Y n := by
  let e := Close.homeo 2 (Homeomorph.Set.univ Y)
  have _ := h.1
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,e.finrank_eq.symm.trans h.2⟩

theorem quadTopology :
    betti ↥(U ∪ Mid) 1 ∧ betti ↥(U ∪ Mid ∪ Last) 1 ∧
    SimplyConnectedSpace X ∧ betti X 1 ∧ SimplyConnectedSpace L ∧ betti L 1 := by
  have h := closingQ
  change betti ↥(A ∪ B ∪ Mid ∪ Last) 1 at h
  rw [coverAll] at h
  have hx := toAll h
  exact ⟨middleQ.1,closingQ,P2Add.full,hx,linkSimply,(transport 1).mp hx⟩

#check firstQ
#print axioms firstQ
#check middleQ
#print axioms middleQ
#check closingQ
#print axioms closingQ
#check toAll
#print axioms toAll
#check quadTopology
#print axioms quadTopology
end Fwd
