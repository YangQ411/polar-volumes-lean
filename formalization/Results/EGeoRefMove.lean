import Results.EGeoRefLabel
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

open Transverse.Label
def refMove (v : ι → Vec) (F : Fan ι) (z : Plane) (q h : Plane) : Plane :=
  q + invM v F z 0 q *ᵥ h

def refIncrement (v : ι → Vec) (F : Fan ι) (z : Plane) (q h : Plane) : Plane :=
  (1/3:ℝ) • ∑ i, Real.log (1 + beta v F z 0 i q h) • normal F z i

@[simp] theorem refIncrement_zero (q : Plane) : refIncrement v F z q 0 = 0 := by
  simp [refIncrement,beta,dot]

@[simp] theorem refMove_zero (q : Plane) : refMove v F z q 0 = q := by
  simp [refMove]

theorem refIncrement_eq (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {q h : Plane} (hq : q ∈ interior (body v z))
    (hb : ∀ i, 0 < 1 + beta v F z 0 i q h) :
    refMove v F z q h ∈ interior (body v z) ∧
    Reference.g v F z (refMove v F z q h) = Reference.g v F z q + refIncrement v F z q h := by
  have he (i) : ℓ v z (refMove v F z q h) i =
      ℓ v z q i * (1 + beta v F z 0 i q h) := label_shift hv 0 i q h
  have hp (i) := signs v F z hv hq i
  constructor
  · rw [open_target F v hv z]
    intro i
    have hm : 0 < ℓ v z (refMove v F z q h) i := he i ▸ mul_pos (hp i) (hb i)
    rw [ℓ] at hm
    linarith
  have hlog (i) : (1 + Real.log (ℓ v z (refMove v F z q h) i)) • normal F z i =
      (1 + Real.log (ℓ v z q i)) • normal F z i +
        Real.log (1 + beta v F z 0 i q h) • normal F z i := by
    rw [he,Real.log_mul (hp i).ne' (hb i).ne',← add_assoc,add_smul]
  unfold Reference.g G refIncrement
  simp_rw [hlog,Finset.sum_add_distrib,smul_add]
  abel

theorem refMove_inv (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (0:Plane → Plane)) y)
    {q : Plane} (hq : q ∈ interior (body v z)) (h : Plane) :
    fderiv ℝ (Reference.g v F z) q (invM v F z 0 q *ᵥ h) = h := by
  let M := Weight.M v F z (fderiv ℝ (0:Plane → Plane)) q
  have hm : M = fderiv ℝ (Reference.g v F z) q := by simp [M,Weight.M]
  have ht : (entries M).det = M.det := LinearMap.det_toMatrix' _
  have hn : IsUnit (entries M).det := by
    rw [ht]
    exact isUnit_iff_ne_zero.mpr (Weight.det_pos v F z _ hv hd q hq).ne'
  rw [← hm,label_inverse v F z hv _ hd _ hq]
  change M ((entries M)⁻¹ *ᵥ h) = _
  have he (b : Plane) : M b = entries M *ᵥ b := (LinearMap.toMatrix'_mulVec M.toLinearMap b).symm
  rw [he,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hn,Matrix.one_mulVec]

#print axioms refIncrement_eq
#print axioms refMove_inv
end FluxJet
end PolarVolumes.LocalLift
