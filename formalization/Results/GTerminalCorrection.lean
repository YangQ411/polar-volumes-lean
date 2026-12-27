import Results.ERebuildMove
import Results.EBanachAmbient
import Results.CompactCriterion
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter Input Label
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 440000

namespace JunctionScale

variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

def correction (v : ι → Vec) (z : Plane) (g : Plane → ℝ) (c : ℝ) (x : Plane) : ℝ :=
  Reference.offset v z x + 3 * g x + c

def field (F : Fan ι) (z : Plane) (g : Plane → ℝ) (x : Plane) : Plane :=
  Reference.offsetGrad F z + (3:ℝ) • baseGrad g x

include hv in
theorem smooth {g : Plane → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    ContDiff ℝ ∞ (correction v z g c) ∧ ContDiff ℝ ∞ (field F z g) ∧
    ∀ x, HasFDerivAt (correction v z g c) (cot (field F z g x)) x := by
  have h₁ : ContDiff ℝ ∞ (Reference.offset v z) := by
    unfold Reference.offset
    simp_rw [affine v F z hv]
    unfold dot
    fun_prop
  refine ⟨(h₁.add (contDiff_const.mul hg)).add contDiff_const,
    contDiff_const.add ((baseGrad_smooth hg).const_smul (3:ℝ)),?_⟩
  intro x
  have h₂ : cot (baseGrad g x) = fderiv ℝ g x := by
    ext a
    rw [baseGrad_eq g]
    simp [cot_apply,dot,dotProduct,Fin.sum_univ_two]
  have e : cot (field F z g x) = cot (Reference.offsetGrad F z) + (3:ℝ) • fderiv ℝ g x := by
    change cotL (Reference.offsetGrad F z + (3:ℝ) • baseGrad g x) = _
    rw [map_add,map_smul,← h₂]
    rfl
  rw [e]
  exact ((Reference.offset_grad v F z hv x).add
    (((hg.differentiable (by simp)) x).hasFDerivAt.const_mul 3)).add_const c

theorem scale_value (v : ι → Vec) (z : Plane) (h g : Plane → ℝ) (c : ℝ)
    (heq : EqOn g h (body v z)) (x : Plane) (hx : x ∈ body v z) :
    entropy v z x + correction v z g c x = 3 * Weight.potential v z h x + c := by
  rw [Weight.potential,Reference.exact_scale,correction,heq hx]
  ring

theorem scale_gradient (k : Plane → Plane) (g : Plane → ℝ)
    (heq : ∀ x ∈ body v z, HasFDerivAt g (cot (k x)) x)
    (x : Plane) (hx : x ∈ body v z) :
    G v F z (field F z g) x = (3:ℝ) • Weight.grad v F z k x := by
  have h : baseGrad g x = k x := by
    funext i
    rw [baseGrad,(heq _ hx).fderiv,cot_apply]
    fin_cases i <;> simp [dot]
  rw [Weight.grad,Reference.g,smul_add,smul_smul,show (3:ℝ)*(1/3) = 1 by norm_num,one_smul,
    G,G,field,h,add_assoc]

#print axioms smooth
#print axioms scale_gradient
end JunctionScale
end PolarVolumes.LocalLift
