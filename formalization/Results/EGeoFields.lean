import Results.EGeoRadial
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

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

def row (C : Z → Matrix Idx Idx ℝ) (r c : Idx) (w : Z) : Matrix Idx Idx ℝ :=
  Matrix.of fun i j => if i = c then C w r j else 0

theorem row_smooth {C : Z → Matrix Idx Idx ℝ} {V : Set Z}
    (hc : SmoothCoeff V C) (r c : Idx) : SmoothCoeff V (row C r c) := by
  intro w hw i j
  by_cases h : i = c
  · simpa only [row, Matrix.of_apply, if_pos h] using hc w hw r j
  simp only [row, Matrix.of_apply, if_neg h]
  exact contDiffAt_const

theorem row_div (C : Z → Matrix Idx Idx ℝ) (f : Z → ℝ) (w : Z) (r c : Idx) :
    divergence (row C r c) f w = jac (fun x => C x *ᵥ realGrad f x) w r c := by
  unfold divergence
  rw [Finset.sum_eq_single c]
  · have he : flux (row C r c) f c = flux C f r := by
      funext z
      simp only [flux,row,Matrix.mulVec,Matrix.of_apply,dotProduct,if_true]
    rw [he]
    rfl
  · intro i _ hi
    have hz : flux (row C r c) f i = fun _ => 0 := by
      funext z
      simp [flux,row,Matrix.mulVec,dotProduct,hi]
    simp [hz,realGrad]
  · simp

theorem jac_fields [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (C : I → Z → Matrix Idx Idx ℝ)
    (hc : ∀ i, SmoothCoeff (closure (A.U i)) (C i)) (r c : Idx) :
    ∃ L : A.TwoSpace α →L[ℝ] X0 (A.weight α) id,
      ∀ (u : A.TwoSpace α) (x : A.Site), val (L u) x =
        jac (fun w => C x.i w *ᵥ realGrad (jetValue u ∘ A.proj x.i) w) x.x r c := by
  let M := fun i => row (C i) r c
  have hm i : SmoothCoeff (closure (A.U i)) (M i) := row_smooth (hc i) r c
  obtain ⟨G,B,hG,hB⟩ := fields H ha hl M hm
  obtain ⟨L,hL⟩ := OpenPath.chart_operator A α G B
  refine ⟨L,?_⟩
  intro u x
  rw [hL, evaluate ha M hm hG hB u x]
  exact row_div _ _ _ _ _

#print axioms jac_fields
end FluxJet
end PolarVolumes.LocalLift
