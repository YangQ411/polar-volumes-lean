import Results.HGlobalCone
import Results.HGlobalReeb
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000


open Comparison

structure PentagonPoint where
  center : Plane
  comparison : Comparison.Statement PentagonGeometry.fan center 3 11 univ
  minimal : ReebSlice.Minimizes PentagonToric.ray (direction center)
  seed : PSeed center

structure HexagonPoint where
  root : ℝ
  inside : root ∈ Ioo (0:ℝ) 1
  cubic : HexagonExact.poly root = 0
  comparison : Comparison.Statement HexagonFan.fan ![1,3*root] 2 3 Flow.diagonal
  minimal : ReebSlice.Minimizes HexagonToric.ray ![3,9*root,3]
  seed : HSeed ![1,3*root]

def chosenP : PentagonPoint := Classical.choice (by
  obtain ⟨z,h,m,⟨s⟩⟩ := pentagon_seed
  exact ⟨⟨z,h,m,s⟩⟩)

def chosenH : HexagonPoint := Classical.choice (by
  obtain ⟨a,ha,e,h,m,⟨s⟩⟩ := hexagon_seed
  exact ⟨⟨a,ha,e,h,m,s⟩⟩)

theorem HexagonPoint.formula (x : HexagonPoint) :
    2 * HexagonFan.fan.polarArea ![1,3*x.root] / 27 =
    (-20*x.root^2 + 52*x.root + 20) / 243 := by
  obtain ⟨u,_,_,h,hf⟩ := Comparison.hexagon
  have e := identify _ _ GoodCone.Hexagon.dual_eq ![1,3*x.root] x.seed.hz
    (x.seed.D.primal x.seed.hz GoodCone.Hexagon.dual_eq HexagonToric.height_one) _ h
  have et : x.root = u := by
    have e1 := congrFun e 1
    simp at e1
    linarith
  rw [et,← h.2.2.2.2.1,hf]
  ring

def PentagonPoint.realized (x : PentagonPoint) : Prop :=
  Diagram.LatticeCone PentagonGeometry.fan PentagonToric.ray PentagonToric.nextIndex Reduction.pentagon ∧
  AffineRealization PentagonToric.ray Toric.pentagonApex ∧
  SasakiEinstein x.seed.chart Pentagon.covered x.seed.hp Reduction.pentagon PentagonToric.nextIndex

def HexagonPoint.realized (x : HexagonPoint) : Prop :=
  Diagram.LatticeCone HexagonFan.fan HexagonToric.ray HexagonToric.nextIndex Reduction.hexagon ∧
  AffineRealization HexagonToric.ray Toric.hexagonApex ∧
  SasakiEinstein x.seed.chart Hexagon.covered x.seed.hp Reduction.hexagon HexagonToric.nextIndex

open Truncation
def PolarMinimum {ι : Type} [Fintype ι] (F : Fan ι) (z : Plane) : Prop :=
  z ∈ interior F.body ∧ ∀ w ∈ interior F.body,
    F.polarArea z ≤ F.polarArea w ∧ (F.polarArea z = F.polarArea w ↔ w = z)

theorem polar_minimum {ι : Type} [Fintype ι] [Nonempty ι] {F : Fan ι} {z : Plane}
    {r d : ℕ} {o : Set Flow.T₃} (h : Comparison.Statement F z r d o) : PolarMinimum F z := by
  refine ⟨h.1,?_⟩
  intro w hw
  have a := unit_factor F z h.1
  have b := unit_factor F w hw
  have hz' := (cone_finite F z h.1 1 (by norm_num)).ne
  have hw' := (cone_finite F w hw 1 (by norm_num)).ne
  obtain ⟨le,eq⟩ := h.2.2.1 w (interior_subset hw)
  refine ⟨by linarith [ENNReal.toReal_mono hw' le],?_,fun e => by rw [e]⟩
  intro he
  apply eq.mp
  apply (ENNReal.toReal_eq_toReal_iff' hz' hw').mp
  linarith

end PolarVolumes.Analytic.LinkIntegral
