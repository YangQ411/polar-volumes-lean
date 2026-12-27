import Results.TransportTrace
import Results.TraceAssembly

noncomputable section
namespace PolarVolumes.TraceRef
open Area Set Transverse Transverse.Input
open PentagonToric (Vec)

def PathBounds {ι : Type} [Fintype ι] (v : ι → Vec) (F : Fan ι) (z : Plane) : Prop :=
  ∃ (V : Barrier (body v z)) (b : ℝ), V.g = Reference.g v F z ∧
    PathData (body v z) (fun x => V.ψ x - b) V.q ∧
    BothEstimates v F z (fun x => V.ψ x - b) V.q

theorem pentagon_estimates :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) ∧
      PathBounds PentagonToric.ray PentagonGeometry.fan z := by
  obtain ⟨z,h,m,T,_⟩ := Input.pentagon
  have good : GoodCone.good PentagonToric.ray PentagonGeometry.fan.next := by
    rw [show PentagonGeometry.fan.next = PentagonToric.nextIndex by funext i; fin_cases i <;> rfl]
    exact GoodCone.Pentagon.all_faces
  obtain ⟨b,d,e⟩ := both_estimates _ _ _ GoodCone.Pentagon.dual_eq h.1 good
    PentagonToric.height_one T (global_pentagon z h.1)
  exact ⟨z,h,m,Reference.barrier _ _ _ T PentagonToric.height_one GoodCone.Pentagon.dual_eq,b,rfl,d,e⟩

theorem hexagon_estimates :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
      PathBounds HexagonToric.ray HexagonFan.fan ![1,3*a] := by
  obtain ⟨a,ha,he,h,m,T,_⟩ := Input.hexagon
  have good : GoodCone.good HexagonToric.ray HexagonFan.fan.next := by
    rw [show HexagonFan.fan.next = HexagonToric.nextIndex by funext i; fin_cases i <;> rfl]
    exact GoodCone.Hexagon.all_faces
  obtain ⟨b,d,e⟩ := both_estimates _ _ _ GoodCone.Hexagon.dual_eq h.1 good
    HexagonToric.height_one T (global_hexagon _ h.1)
  exact ⟨a,ha,he,h,m,Reference.barrier _ _ _ T HexagonToric.height_one GoodCone.Hexagon.dual_eq,b,rfl,d,e⟩

#print axioms pentagon_estimates
#print axioms hexagon_estimates
end PolarVolumes.TraceRef
