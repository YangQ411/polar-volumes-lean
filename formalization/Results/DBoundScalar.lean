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

theorem Genuine.scalar_eq (g : A.ZeroSpace α) :
    -⟪H.load hk ha g,J hk W hw (unitTest hk W hw)⟫ / ‖J hk W hw (unitTest hk W hw)‖^2 =
      -(∫ q in body v z, descend g q) / volume.real (body v z) := by
  have hv : ‖Model.A hk one‖^2 = volume.real (body v z) := by
    apply (realize_norm hk tests.subtype (fun u => (tests_smooth u).continuous) one).trans
    change (∫ _ in body v z, ‖(1:ℝ)‖^2) = _
    simp
  have he : ⟪H.load hk ha g,Model.A hk one⟫ = ∫ q in body v z, descend g q := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [H.load_eq hk ha g,
      realize_ae hk tests.subtype (fun f => (tests_smooth f).continuous) one] with q hq h1
    change Model.A hk one q = 1 at h1
    rw [hq,h1,Real.inner_apply,mul_one]
  change -⟪H.load hk ha g,Model.A hk one⟫ / ‖Model.A hk one‖^2 = _
  rw [he,hv]

#print axioms Genuine.scalar_eq
end PolarVolumes.LocalLift
