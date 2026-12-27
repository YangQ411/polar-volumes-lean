import Results.GPathGlobal
import Results.GTerminalMain
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

open Continuation
variable {ι I : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)


variable (hz : z ∈ interior F.body)
variable (T : PathData (body v z) φ₀ p₀) {A : Cover I Z4 Plane} {α : ℝ}
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (hr : EntropyReference height hv T.target φ₀ p₀)

def PolygonPathII [Nonempty ι] (z : Plane) : Prop :=
  ∃ (hz : z ∈ interior F.body)
    (J : Type) (_ : Finite J) (A : Cover J Z4 Plane) (_ : Genuine v z A)
    (f₀ : Plane → ℝ) (p : Plane → Plane) (D : PathData (body v z) f₀ p),
    EntropyReference height hv D.target f₀ p ∧
    (∀ t ∈ Icc (0:ℝ) 1, PathISolved height hv D t) ∧
    Junction height hv D A ∧
    (∃ b ∈ Ioo (0:ℝ) 1, Icc 0 b ⊆ pathIISet height hv D) ∧
    PositiveEstimates height hv D ∧
    pathIISet height hv D = Icc (0:ℝ) 1 ∧
    (∀ t ∈ Icc (0:ℝ) 1, PathIISolved height hv D t) ∧
    TerminalII height hv hz D

include hz in
theorem polygon_path_II [Nonempty ι] (ho : PolygonPathI height hv z)
    (hb : ∀ {f₀ p} (D : PathData (body v z) f₀ p),
      EntropyReference height hv D.target f₀ p → PositiveEstimates height hv D) :
    PolygonPathII height hv z := by
  obtain ⟨J,hJ,A,H,f₀,p,D,h,_,_,_,_,hI,hj⟩ := ho
  have hm := hb D h
  obtain ⟨hf,hs⟩ := path_II_global_existence height hv hz D H h hm hj
  exact ⟨hz,J,hJ,A,H,f₀,p,D,h,hI,hj,path_II_initial_interval height hv D hj,hm,hf,hs,
    path_II_terminal height hv hz D H (hs 1 ⟨zero_le_one,le_rfl⟩)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem pentagon_path_II_endpoint :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) ∧
      PolygonPathII PentagonToric.height_one GoodCone.Pentagon.dual_eq z := by
  obtain ⟨z,h,m,u⟩ := pentagon_path_I_endpoint
  exact ⟨z,h,m,polygon_path_II _ _ h.1 u (fun D hr _ hδ => pentagon_fixed_metric_II h.1 D hr hδ.1 hδ.2)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem hexagon_path_II_endpoint :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
      PolygonPathII HexagonToric.height_one GoodCone.Hexagon.dual_eq ![1,3*a] := by
  obtain ⟨a,ha,he,h,m,u⟩ := hexagon_path_I_endpoint
  exact ⟨a,ha,he,h,m,polygon_path_II _ _ h.1 u (fun D hr _ hδ => hexagon_fixed_metric_II h.1 D hr hδ.1 hδ.2)⟩

#print axioms pentagon_path_II_endpoint
#print axioms hexagon_path_II_endpoint
end PolarVolumes.LocalLift
