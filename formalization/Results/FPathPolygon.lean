import Results.FPathGlobal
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

def PolygonPathI (z : Plane) : Prop :=
  ∃ (J : Type) (_ : Finite J) (A : Cover J Z4 Plane) (_ : Genuine v z A)
    (f₀ : Plane → ℝ) (p : Plane → Plane) (D : PathData (body v z) f₀ p),
    EntropyReference height hv D.target f₀ p ∧ First f₀ p p 0 0 ∧ Normalized f₀ f₀ p ∧
    FixedMetric height hv D ∧ pathISet height hv D = Icc (0:ℝ) 1 ∧
    (∀ t ∈ Icc (0:ℝ) 1, PathISolved height hv D t) ∧ Junction height hv D A

include hz in
theorem polygon_path_I [Nonempty ι] (ho : PolygonOpenness height hv z)
    (hb : ∀ {f₀ p} (D : PathData (body v z) f₀ p),
      EntropyReference height hv D.target f₀ p → FixedMetric height hv D) :
    PolygonPathI height hv z := by
  obtain ⟨J,hJ,A,H,f₀,p,D,h,he,hn,_⟩ := ho
  have hm := hb D h
  obtain ⟨hf,hs⟩ := path_I_global_existence height hv hz D H h hm
  exact ⟨J,hJ,A,H,f₀,p,D,h,he,hn,hm,hf,hs,path_II_actual_start height hv hz D H h hm⟩

omit [Fintype ι] [DecidableEq ι] in
theorem pentagon_path_I_endpoint :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) ∧
      PolygonPathI PentagonToric.height_one GoodCone.Pentagon.dual_eq z := by
  obtain ⟨z,h,m,u⟩ := pentagon_open
  exact ⟨z,h,m,polygon_path_I _ _ h.1 u (fun D hr => pentagon_fixed_metric h.1 D hr)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem hexagon_path_I_endpoint :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
      PolygonPathI HexagonToric.height_one GoodCone.Hexagon.dual_eq ![1,3*a] := by
  obtain ⟨a,ha,he,h,m,u⟩ := hexagon_open
  exact ⟨a,ha,he,h,m,polygon_path_I _ _ h.1 u (fun D hr => hexagon_fixed_metric h.1 D hr)⟩

#print axioms pentagon_path_I_endpoint
#print axioms hexagon_path_I_endpoint
end PolarVolumes.LocalLift
