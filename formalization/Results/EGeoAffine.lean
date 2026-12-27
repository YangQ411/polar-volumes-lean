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

theorem affine_det (T : Plane ≃ₗ[ℝ] Plane) (q₀ t : Plane) (G : Plane → Plane)
    (d : DifferentiableAt ℝ G (fromCorner T q₀ t)) :
    (entries (fderiv ℝ (inFrame T q₀ G) t)).det =
      (entries (fderiv ℝ G (fromCorner T q₀ t))).det := by
  let R := T.toContinuousLinearEquiv.toContinuousLinearMap
  have he := ((R.hasFDerivAt).comp t (d.hasFDerivAt.comp t (fromCorner_diff T q₀ t))).fderiv
  change fderiv ℝ (inFrame T q₀ G) t = _ at he
  rw [he]
  change (LinearMap.toMatrix' (T.toLinearMap.comp
    ((fderiv ℝ G (fromCorner T q₀ t)).toLinearMap.comp T.symm.toLinearMap))).det = _
  have i : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => T.symm_apply_apply x
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,Matrix.det_mul,Matrix.det_mul,
    mul_comm, mul_assoc,← Matrix.det_mul,← LinearMap.toMatrix'_comp,i,
    LinearMap.toMatrix'_id,Matrix.det_one,mul_one]
  rfl

theorem quotient_det (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (G : Plane → Plane) (w : Z)
    (hd : (Matrix.diagonal (y w)).det ≠ 0)
    (hg : DifferentiableAt ℝ G (liftPoint T q₀ w)) :
    ordered (jac (radialFlux (radialQuot T q₀ G)) w) (jac (radialFlux (radialQuot T q₀ G)) w) =
      (entries (fderiv ℝ G (liftPoint T q₀ w))).det := by
  unfold liftPoint at hg ⊢
  have d : DifferentiableAt ℝ (inFrame T q₀ G) (y w) :=
    T.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp _
      (hg.comp (y w) (fromCorner_diff T q₀ _).differentiableAt)
  have df : DifferentiableAt ℝ (radialQuot T q₀ G) (y w) := by
    apply differentiableAt_pi.mpr
    intro i
    have hi : DifferentiableAt ℝ (fun x => inFrame T q₀ G x i) (y w) :=
      differentiableAt_pi.mp d i
    have hj : DifferentiableAt ℝ (fun x : Plane => x i) (y w) :=
      (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).differentiableAt
    change DifferentiableAt ℝ (fun x : Plane => inFrame T q₀ G x i / x i) (y w)
    simp only [div_eq_mul_inv]
    exact hi.mul ((differentiableAt_inv (nz_coord hd i)).comp (y w) hj)
  have ev : planar (radialQuot T q₀ G) =ᶠ[𝓝 (y w)] inFrame T q₀ G := by
    have h : ∀ᶠ a in 𝓝 (y w), ∀ i, a i ≠ 0 :=
      eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_ne (nz_coord hd i)
    filter_upwards [h] with a ha
    funext i
    unfold planar radialQuot
    field_simp [ha i]
  rw [radial_det _ _ df,ev.fderiv_eq,affine_det _ _ _ _ hg]

#print axioms quotient_det
end FluxJet
end PolarVolumes.LocalLift
