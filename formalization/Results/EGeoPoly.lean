import Results.DInverseRealize
import Results.EGeoFields
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet


variable {X K : Type} [TopologicalSpace K] [DiscreteTopology K] [NormedAddCommGroup X] [NormedSpace ℝ X] {w : K → K → ℝ}

def poly {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : Bilin Y) (J : Idx → Idx → X →L[ℝ] Y) : Lifted.QuadraticMap X Y :=
  m.bilinearComp (J (0,0) (0,0) + J (0,1) (0,1)) (J (1,0) (1,0) + J (1,1) (1,1)) -
  (m.bilinearComp (J (0,0) (1,0)) (J (1,0) (0,0)) + m.bilinearComp (J (0,0) (1,1)) (J (1,1) (0,0)) +
   (m.bilinearComp (J (0,1) (1,0)) (J (1,0) (0,1)) + m.bilinearComp (J (0,1) (1,1)) (J (1,1) (0,1))))

theorem poly_at (J : Idx → Idx → X →L[ℝ] X0 w id) (u : X) (x : K) :
    val (poly (X:=X) (Y:=X0 w id) (product w id) J u u) x =
      ordered (fun i j => val (J i j u) x) (fun i j => val (J i j u) x) := by
  simp only [ordered, Fin.sum_univ_two, diag]
  rfl

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

theorem ordered_fields [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (C : I → Z → Matrix Idx Idx ℝ)
    (hc : ∀ i, SmoothCoeff (closure (A.U i)) (C i)) :
    ∃ B : Lifted.QuadraticMap (A.TwoSpace α) (X0 (A.weight α) id),
      ∀ (u : A.TwoSpace α) (x : A.Site),
        let J := jac (fun w => C x.i w *ᵥ realGrad (jetValue u ∘ A.proj x.i) w) x.x
        val (B u u) x = ordered J J := by
  choose J hJ using jac_fields H ha hl C hc
  refine ⟨poly (X:=A.TwoSpace α) (Y:=X0 (A.weight α) id) (product (A.weight α) id) J,?_⟩
  intro u x
  rw [poly_at]
  simp only [hJ]
#print axioms ordered_fields
end FluxJet
end PolarVolumes.LocalLift
