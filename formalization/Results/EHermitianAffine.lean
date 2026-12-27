import Results.EHermitianLog
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

namespace Expo
open Transverse.Label

def translate (T : Plane ≃ₗ[ℝ] Plane) : Plane →L[ℝ] Plane :=
  (linearPart T)ᵀ.mulVecLin.toContinuousLinearMap

lemma translate_det (T : Plane ≃ₗ[ℝ] Plane) :
    (translate T).det = (linearPart T).det := by
  change LinearMap.det (translate T).toLinearMap = _
  rw [← LinearMap.det_toMatrix']
  have he : LinearMap.toMatrix' (translate T).toLinearMap = (linearPart T)ᵀ := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    change ((linearPart T)ᵀ *ᵥ Pi.single j 1) i = _
    rw [Matrix.mulVec_single_one]; rfl
  rw [he,Matrix.det_transpose]

theorem translate_pos (T : Plane ≃ₗ[ℝ] Plane) :
    translate T (basis2 0) ≠ 0 := by
  intro h
  have hn := (linearPart_unit T).ne_zero
  rw [← translate_det,det_two] at hn
  unfold basis2 at h
  simp [h] at hn

lemma pair_translate (T : Plane ≃ₗ[ℝ] Plane) (a b : Plane) :
    dot a (translate T b) = dot (T a) b := by
  have hx : ∀ x y : Plane, dot x y = x ⬝ᵥ y := fun x y => by
    simp [dot,dotProduct,Fin.sum_univ_two]
  rw [hx,hx]
  change a ⬝ᵥ ((linearPart T)ᵀ *ᵥ b) = _
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.transpose_transpose,
    linearPart,LinearMap.toMatrix'_mulVec]
  rfl

def composeGrad (T : Plane ≃ₗ[ℝ] Plane) (p : Plane → Plane) (q₀ : Plane) (x : Plane) :=
  T (p (translate T x) - q₀)

def composePot (T : Plane ≃ₗ[ℝ] Plane) (f : Plane → ℝ) (q₀ : Plane) (x : Plane) :=
  f (translate T x) - dot (translate T x) q₀

theorem compose_gradient (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane)
    {f : Plane → ℝ} {p : Plane → Plane} (hg : ∀ x, HasFDerivAt f (cot (p x)) x)
    (x : Plane) : HasFDerivAt (composePot T f q₀) (cot (composeGrad T p q₀ x)) x := by
  have hh := ((hg _).comp x (translate T).hasFDerivAt).sub
    ((cot q₀).hasFDerivAt.comp x (translate T).hasFDerivAt)
  have he : (fun y => f (translate T y) - cot q₀ (translate T y)) = composePot T f q₀ := by
    funext y
    simp [composePot,cot_apply,dot,mul_comm]
  rw [← he]
  convert hh using 1
  · rfl
  ext v
  change dot (T (p (translate T x) - q₀)) v = dot (p (translate T x)) (translate T v) - dot q₀ (translate T v)
  rw [← pair_translate]
  simp [dot,sub_mul]
  ring

#print axioms compose_gradient
#print axioms translate_pos
end Expo
end PolarVolumes.LocalLift
