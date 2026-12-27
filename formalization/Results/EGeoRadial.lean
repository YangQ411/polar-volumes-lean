import Results.DGeoOperator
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

/-- The block derivative of a real vector field in its two complex planes. -/
def jac (V : Z → Idx → ℝ) (z : Z) (u v : Idx) : ℝ :=
  realGrad (fun a => V a u) z v

def diag (J : Idx → Idx → ℝ) (i : Fin 2) :=
  J (i,0) (i,0) + J (i,1) (i,1)

/-- This ordered pairing polarizes the quadratic coefficient of the
determinant. The diagonal value alone is independent of the chosen chart. -/
def ordered (J K : Idx → Idx → ℝ) : ℝ :=
  diag J 0 * diag K 1 - ∑ i : Fin 2, ∑ j : Fin 2, J (0,i) (1,j) * K (1,j) (0,i)

theorem radial_jac (H : Plane → Plane) (w : Z)
    (hd : DifferentiableAt ℝ H (y w)) (u v : Idx) :
    jac (radialFlux H) w u v =
      realVec w u / 2 * (realVec w v / 2 * baseGrad (fun q => H q u.1) (y w) v.1) +
      H (y w) u.1 * ((2:ℝ)⁻¹ * (Pi.single v 1 : Idx → ℝ) u) := by
  let P := (ContinuousLinearMap.proj u.1 : TwoC →L[ℝ] ℂ)
  let R := (if u.2 = 0 then Complex.reCLM else Complex.imCLM).comp P
  have r (a : TwoC) : realVec a u = R a := by
    by_cases h : u.2 = 0 <;> simp [realVec,R,P,h]
  have haxis : R (axis v) = (Pi.single v 1 : Idx → ℝ) u := by rw [← r,axis_single]
  let V : Plane → ℝ := fun q => H q u.1
  have hv : DifferentiableAt ℝ V (y w) := (differentiableAt_pi.mp hd u.1)
  have g := gradient_lift V w hv
  have a := ((R.hasFDerivAt (x:=w)).fun_mul (hasFDerivAt_const ((2:ℝ)⁻¹) w)).fun_mul
    (hv.comp w (y_smooth.differentiable (by simp) w)).hasFDerivAt
  unfold jac
  simp_rw [radial_entry,r,div_eq_mul_inv]
  change fderiv ℝ (fun b => R b * (2:ℝ)⁻¹ * (V ∘ y) b) w (axis v) = _
  rw [a.fderiv]
  have hc : fderiv ℝ (V ∘ y) w (axis v) =
      (realVec w v / 2 * baseGrad V (y w) v.1) := by
    change realGrad (V ∘ y) w v = _
    rw [g]
    simp [Matrix.mulVec,dotProduct,L,ite_mul]
  simp only [add_apply, smul_apply,zero_apply,smul_eq_mul,haxis,hc, ← r]
  dsimp only [V,Function.comp_apply]
  ring

def planar (H : Plane → Plane) (x : Plane) : Plane := fun i => x i * H x i

theorem planar_deriv (H : Plane → Plane) (x : Plane) (hd : DifferentiableAt ℝ H x)
    (i j : Fin 2) :
    entries (fderiv ℝ (planar H) x) i j =
      x i * baseGrad (fun q => H q i) x j + H x i * (Pi.single j 1 : Plane) i := by
  let P := (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ)
  have h : DifferentiableAt ℝ (planar H) x :=
    differentiableAt_pi.mpr fun b =>
      ((ContinuousLinearMap.proj b : Plane →L[ℝ] ℝ).differentiableAt).mul (differentiableAt_pi.mp hd b)
  have eq := (P.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  change fderiv ℝ (fun a => P a * H a i) x = _ at eq
  rw [fderiv_fun_mul P.differentiableAt (differentiableAt_pi.mp hd i),P.hasFDerivAt.fderiv] at eq
  rw [entries_apply]
  exact (DFunLike.congr_fun eq (Pi.single j 1)).symm

theorem radial_diag (H : Plane → Plane) (w : Z)
    (hd : DifferentiableAt ℝ H (y w)) (i : Fin 2) :
    diag (jac (radialFlux H) w) i = entries (fderiv ℝ (planar H) (y w)) i i := by
  rw [diag,radial_jac H w hd,radial_jac H w hd,planar_deriv H _ hd]
  simp [realVec]
  conv_rhs => lhs; lhs; rw [y_expand]
  ring

theorem radial_det (H : Plane → Plane) (w : Z)
    (hd : DifferentiableAt ℝ H (y w)) :
    ordered (jac (radialFlux H) w) (jac (radialFlux H) w) =
      (entries (fderiv ℝ (planar H) (y w))).det := by
  rw [ordered, Matrix.det_fin_two, radial_diag H w hd, radial_diag H w hd]
  congr 1
  simp only [Fin.sum_univ_two, radial_jac H w hd,planar_deriv H _ hd]
  simp [realVec,Pi.single_apply]
  conv_rhs =>
    lhs; lhs; rw [y_expand]
  conv_rhs =>
    rhs; lhs; rw [y_expand]
  ring

#print axioms radial_det
end FluxJet
end PolarVolumes.LocalLift
