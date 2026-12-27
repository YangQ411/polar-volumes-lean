import Results.DBoundLoad
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 12000
set_option synthInstance.maxHeartbeats 300000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}
open Linearization Linearization.Model

variable (H : Genuine v z A) (hk : IsCompact (body v z)) (ha : 0 < α)
    (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] ℂ) (hw : Continuous W)

theorem Genuine.inverse_estimate
    (R : Model.L (body v z) ℝ × ℝ →L[ℝ] space hk W hw × ℝ)
    {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : A.ZeroSpace α) (b : ℝ) (u : A.TwoSpace α),
      let v := R (H.load hk ha g,b)
      ‖u‖ ≤ C * (‖J hk W hw v.1‖ + ‖g‖ + |v.2|) → ‖u‖ + |v.2| ≤ D * (‖g‖ + |b|) := by
  let j := J hk W hw
  let L := Real.sqrt (volume.real (body v z))
  let K := ‖R‖ * (L + 1)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨C * (‖j‖ * K + 1 + K) + K,by positivity,?_⟩
  intro g b u v hu
  let B := ‖g‖ + |b|
  have hb : max ‖H.load hk ha g‖ |b| ≤ (L+1) * B := by
    apply max_le
    · apply (H.load_norm hk ha g).trans
      change L * ‖g‖ ≤ _
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (le_add_of_nonneg_right (abs_nonneg b)) (norm_nonneg g) (by positivity)
    · exact (le_add_of_nonneg_left (norm_nonneg g)).trans
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left hL))
  have hv : ‖v‖ ≤ K * B := by
    rw [show K = ‖R‖ * (L+1) from rfl,mul_assoc]
    apply (R.le_opNorm _).trans
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg R)
  have h1 : ‖v.1‖ ≤ K * B := (show ‖v.1‖ ≤ ‖v‖ by rw [Prod.norm_def]; exact le_max_left ..).trans hv
  have h2 : |v.2| ≤ K * B := (show |v.2| ≤ ‖v‖ by
    rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_right ..).trans hv
  have h3 : ‖j v.1‖ ≤ ‖j‖ * K * B := by
    rw [mul_assoc]
    exact (j.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg j))
  have hg : ‖g‖ ≤ B := le_add_of_nonneg_right (abs_nonneg _)
  calc
    ‖u‖ + |v.2| ≤ C * (‖j‖ * K * B + B + K * B) + K * B :=
      add_le_add (hu.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h3 hg) h2) hC.le)) h2
    _ = (C * (‖j‖ * K + 1 + K) + K) * B := by ring

#print axioms Genuine.inverse_estimate
end PolarVolumes.LocalLift
