import Results.DEnergyStart
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 13000
set_option synthInstance.maxHeartbeats 350000

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

/-- Normalized Path I data at zero for the uncorrected entropy, with its
actual labelled barrier and reference potential. -/
def EntropyStart (z : Plane) (T : Target (body v z)) : Prop :=
    ∃ (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
      (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
      (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
      (b : ℝ),
      let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height T.compact
      let f := fun x => U.ψ x - b
      PathData (body v z) f U.q ∧ First f U.q U.q 0 0 ∧ Normalized f f U.q

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem pentagon_entropy_start :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) ∧
      ∃ T : Target (body PentagonToric.ray z),
        EntropyStart PentagonToric.height_one GoodCone.Pentagon.dual_eq z T := by
  obtain ⟨z,h,m,T,_⟩ := Input.pentagon
  have hg : GoodCone.good PentagonToric.ray PentagonGeometry.fan.next := by
    rw [show PentagonGeometry.fan.next = PentagonToric.nextIndex by funext i; fin_cases i <;> rfl]
    exact GoodCone.Pentagon.all_faces
  exact ⟨z,h,m,T,entropy_start PentagonToric.height_one GoodCone.Pentagon.dual_eq h.1 hg T⟩

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem hexagon_entropy_start :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
      ∃ T : Target (body HexagonToric.ray ![1,3*a]),
        EntropyStart HexagonToric.height_one GoodCone.Hexagon.dual_eq ![1,3*a] T := by
  obtain ⟨a,ha,he,h,m,T,_⟩ := Input.hexagon
  have hg : GoodCone.good HexagonToric.ray HexagonFan.fan.next := by
    rw [show HexagonFan.fan.next = HexagonToric.nextIndex by funext i; fin_cases i <;> rfl]
    exact GoodCone.Hexagon.all_faces
  exact ⟨a,ha,he,h,m,T,entropy_start HexagonToric.height_one GoodCone.Hexagon.dual_eq h.1 hg T⟩

#print axioms pentagon_entropy_start
#print axioms hexagon_entropy_start
end PolarVolumes.LocalLift
