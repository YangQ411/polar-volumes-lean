import Results.EOpenMain
import Results.EPolygonSpec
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
include hz in
theorem supplied_stages [Finite I] [Nonempty ι] (T : PathData (body v z) φ₀ p₀)
    (hr : EntropyReference height hv T.target φ₀ p₀)
    {A : Cover I Z4 Plane} (H : Genuine v z A) {α : ℝ} (ha : 0 < α) (hl : α < 1) :
    SuppliedStages height hv T A α := by
  intro h k dh dk hd b U f hn
  have main := smooth_admissible_open height hv hz T h k dh dk hd H ha hl hr
  refine ⟨fun t ht c he => main .first b t c ht hn he,?_,
    fun t ht c he => main .second b t c ht hn he⟩
  intro c he
  obtain ⟨h0,hj⟩ := T.join c f U.q (U.primal.shift b) he
  exact ⟨h0,hj,main .second b 0 0 (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) hn hj⟩

include hz in
theorem entropy_open [Nonempty ι] (T : Target (body v z)) (he : EntropyStart height hv z T)
    (cover : RealizedCover v z) : PolygonOpenness height hv z := by
  obtain ⟨J,hJ,A,hU,hp,_⟩ := cover
  let H : Genuine v z A := ⟨hU,hp⟩
  obtain ⟨dh,dk,hd,b,D,eq,hn⟩ := he
  let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height T.compact
  let f := fun x => U.ψ x - b
  have hr : EntropyReference height hv D.target f U.q := ⟨dh,dk,hd,b,rfl,rfl⟩
  refine ⟨J,hJ,A,H,f,U.q,D,hr,eq,hn,?_⟩
  intro α ha hl
  exact ⟨smooth_admissible_open height hv hz D (fun _ => 0) (fun _ => 0) dh dk hd H ha hl hr
    .first b 0 0 (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) hn eq,
    supplied_stages height hv hz D hr H ha hl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem pentagon_open :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) ∧
      PolygonOpenness PentagonToric.height_one GoodCone.Pentagon.dual_eq z := by
  obtain ⟨z,h,m,T,s⟩ := pentagon_entropy_start
  exact ⟨z,h,m,entropy_open PentagonToric.height_one GoodCone.Pentagon.dual_eq
    h.1 T s (pentagon_cover h.1)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem hexagon_open :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
      PolygonOpenness HexagonToric.height_one GoodCone.Hexagon.dual_eq ![1,3*a] := by
  obtain ⟨a,ha,he,h,m,T,s⟩ := hexagon_entropy_start
  exact ⟨a,ha,he,h,m,entropy_open HexagonToric.height_one GoodCone.Hexagon.dual_eq
    h.1 T s (hexagon_cover h.1)⟩

#print axioms supplied_stages
#print axioms entropy_open
#print axioms pentagon_open
#print axioms hexagon_open
end PolarVolumes.LocalLift
