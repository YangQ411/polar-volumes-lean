import Results.NewtonCover
import Results.LiftedRealize
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 1000000

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}
  {A : Cover J Z4 Plane} {α : ℝ}
  {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane}

lemma one_jet (A : Cover J Z4 Plane) (α : ℝ) :
    ∃ e : A.TwoSpace α, ‖A.inclusion α e‖ ≤ 1 ∧ ∀ x, (A.inclusion α e).val.val.1 x = 1 := by
  obtain ⟨u,hu,he⟩ := A.realize_zero (α:=α) zero_le_one (fun _ => 1) (fun x => by simp)
    (fun x y _ => by simp; positivity) (fun _ _ _ => rfl)
  have h : (u,0,0) ∈ jets (A.weight α) A.point A.U A.coord := by
    intro i x _
    constructor
    · change HasFDerivAt (fun y => u.val.val.1 (A.coord i y)) (0 : Grad Z4) x
      simp_rw [he]
      exact hasFDerivAt_const _ _
    · exact hasFDerivAt_const (0 : Grad Z4) x (𝕜:=ℝ)
  exact ⟨⟨_,h⟩,hu,he⟩

#print axioms one_jet
end PolarVolumes.LocalLift