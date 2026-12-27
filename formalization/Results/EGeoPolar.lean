import Results.DGeoOperator
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet

variable {X K Y : Type} [TopologicalSpace K] [DiscreteTopology K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {w : K → K → ℝ}
open OpenPath ContinuousLinearMap

theorem restrict_bilinear {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Submodule ℝ Y) (P : Lifted.QuadraticMap X Y) (hc : ∀ u v, P u v ∈ S) :
    ∃ M : Lifted.QuadraticMap X S, ∀ u v, (M u v).val = P u v := by
  let B : X →ₗ[ℝ] X →ₗ[ℝ] S := LinearMap.mk₂ ℝ (fun u v => (⟨P u v,hc u v⟩ : S))
    (fun u v t => Subtype.ext (by
      change P (u+v) t = P u t + P v t
      rw [map_add,add_apply]))
    (fun c u v => Subtype.ext (by
      change P (c • u) v = c • P u v
      rw [map_smul,smul_apply]))
    (fun u v t => Subtype.ext (map_add (P u) v t))
    (fun c u v => Subtype.ext (map_smul (P u) c v))
  have hb (u v : X) : ‖B u v‖ ≤ ‖P‖ * ‖u‖ * ‖v‖ := by
    change ‖P u v‖ ≤ _
    exact ((P u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (P.le_opNorm u) (norm_nonneg _))
  exact ⟨B.mkContinuous₂ ‖P‖ hb, fun _ _ => rfl⟩

theorem make_symmetric {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S T : Submodule ℝ Y) (B : Lifted.QuadraticMap X S)
    (h : ∀ u, (B u u).val ∈ T) :
    ∃ Q : Lifted.QuadraticMap X T, ∀ u, (Q u u).val = (B u u).val := by
  let P : Lifted.QuadraticMap X Y := (ContinuousLinearMap.compL ℝ X S Y S.subtypeL).comp B
  let C := (1/2:ℝ) • (P + P.flip)
  have hb (u : X) : P u u ∈ T := h u
  have hc (u v : X) : C u v ∈ T := by
    change (1/2:ℝ) • (P u v + P v u) ∈ T
    apply T.smul_mem
    have he : P u v + P v u = P (u+v) (u+v) - P u u - P v v := by
      rw [map_add P,add_apply,map_add,map_add]
      abel
    rw [he]
    exact T.sub_mem (T.sub_mem (hb _) (hb _)) (hb _)
  obtain ⟨Q,hQ⟩ := restrict_bilinear T C hc
  refine ⟨Q,fun u => ?_⟩
  rw [hQ]
  change (1/2:ℝ) • (P u u + P u u) = P u u
  rw [← two_smul ℝ,smul_smul]
  norm_num

theorem descend_quadratic (p : K → Y)
    (B : Lifted.QuadraticMap X (X0 w id))
    (h : ∀ u x y, p x = p y → val (B u u) x = val (B u u) y) :
    ∃ Q : Lifted.QuadraticMap X (X0 w p), ∀ u x, val (Q u u) x = val (B u u) x := by
  obtain ⟨M,hM⟩ := make_symmetric (Y:=Lifted.Field w ℝ)
    (compatible w id) (compatible w p) B h
  exact ⟨M,fun u x => congrArg (fun a : Lifted.Field w ℝ => a.val.1 x) (hM u)⟩

#print axioms descend_quadratic
end FluxJet
end PolarVolumes.LocalLift
