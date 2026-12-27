import Results.CWeakMap
import Results.HomogeneousPoint
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology
set_option maxHeartbeats 600000

def Dball (n : ℕ) : Set Z := fourEquiv ⁻¹' ball (0:E) ((n:ℝ)/64)

lemma Dopen (n) : IsOpen (Dball n) := isOpen_ball.preimage fourEquiv.continuous

lemma Dconvex (n) : Convex ℝ (Dball n) :=
  (convex_ball (0:E) ((n:ℝ)/64)).linear_preimage fourEquiv.toLinearEquiv.toLinearMap

lemma Dclosed (n) : closure (Dball n) ⊆ fourEquiv ⁻¹' closedBall (0:E) ((n:ℝ)/64) :=
  closure_minimal (preimage_mono ball_subset_closedBall) (isClosed_closedBall.preimage fourEquiv.continuous)

lemma Dcompact (n) : IsCompact (closure (Dball n)) := by
  apply ((isCompact_closedBall (0:E) ((n:ℝ)/64)).image fourEquiv.symm.continuous).of_isClosed_subset
    isClosed_closure
  intro x hx
  exact ⟨fourEquiv x,Dclosed n hx,fourEquiv.symm_apply_apply x⟩

lemma Dinside {n m : ℕ} (h : n < m) : closure (Dball n) ⊆ Dball m := by
  have he : (n:ℝ)/64 < (m:ℝ)/64 := by gcongr
  exact (Dclosed n).trans (preimage_mono (closedBall_subset_ball he))

lemma Dsub {n m : ℕ} (h : n < m) : Dball n ⊆ Dball m := subset_closure.trans (Dinside h)

lemma Deight {w : Z} (hw : w ∈ closure (Dball 8)) : ‖fourEquiv w‖ ≤ 1/8 := by
  have he : fourEquiv w ∈ closedBall (0:E) (((8:ℕ):ℝ) / 64) := by exact Dclosed 8 hw
  rw [mem_closedBall,dist_zero_right] at he
  exact he.trans (by norm_num)

lemma Dstrip (w : Z) (hw : w ∈ Dball 7) : |Dirichlet.first w| ≤ 1 := by
  have h := Deight ((Dinside (by decide : 7 < 8)) (subset_closure hw) |> subset_closure)
  change ‖euclidean w‖ ≤ _ at h
  change |(w 0).re| ≤ _
  refine (Complex.abs_re_le_norm _).trans ?_
  nlinarith [euclidean_norm w, sq_nonneg ‖w 1‖,norm_nonneg (euclidean w)]

lemma Dmaps {x₀ : E} {S : M} {ρ : ℝ} {D : Set Z}
    (h : ∀ x : E, ‖x‖ ≤ 1/4 → T x₀ S ρ x ∈ fourEquiv.symm ⁻¹' D) :
    MapsTo (F x₀ S ρ) (closure (Dball 8)) D := fun _ hz =>
  h _ ((Deight hz).trans (by norm_num))

#print axioms Dmaps
#print axioms Dstrip
end PolarVolumes.Schauder.Newton.Affine