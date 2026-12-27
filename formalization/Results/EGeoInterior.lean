import Results.EGeoAffine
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

variable (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {k : Plane → Plane}
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)

include hv dk hd hU in
theorem interior_det (H : Genuine v z A) (ha : 0 < α) (u : A.TwoSpace α)
    {s : Set Plane} (a : LiftDomain v z s)
    (w : Z) (hw : liftPoint a.T a.q₀ w ∈ interior (body v z)) :
    let J := jac (fun x => blockAt a F k x *ᵥ realGrad (jetValue u ∘ liftPoint a.T a.q₀) x) w
    ordered J J = (entries (fderiv ℝ (baseFlux (invM v F z k) (jetValue u))
      (liftPoint a.T a.q₀ w))).det := by
  intro J
  let G := baseFlux (invM v F z k) (jetValue u)
  have hp (x : Z) (hx : liftPoint a.T a.q₀ x ∈ interior (body v z)) :
      (Matrix.diagonal (y x)).det ≠ 0 := by
    rw [← corner_lift a.T a.q₀ x,Matrix.det_diagonal,Fin.prod_univ_two,
      ← (a.patch.matchLabels _).1,← (a.patch.matchLabels _).2]
    exact (mul_pos (Residual.labels_pos v F z _ hx hv a.i)
      (Residual.labels_pos v F z _ hx hv a.j)).ne'
  have eu : J = jac (radialFlux (radialQuot a.T a.q₀ G)) w := by
    have he := (isOpen_interior.preimage (lift_smooth a.T a.q₀).continuous).eventually_mem hw
    funext r c
    have eq : (fun x => (blockAt a F k x *ᵥ realGrad (jetValue u ∘ liftPoint a.T a.q₀) x) r)
        =ᶠ[𝓝 w] fun x => radialFlux (radialQuot a.T a.q₀ G) x r := by
      filter_upwards [he] with x hx
      change liftPoint a.T a.q₀ x ∈ interior (body v z) at hx
      have hh := a.patch.congruence hv dk U hU _ hx
      rw [corner_lift] at hh
      refine congrFun (RadialJet.flux_eq a.T a.q₀ (remainder v F z a.T a.q₀ a.i a.j k) (jetValue u)
        (invM v F z k) x ((H.interior_c2 hv u ha hx).differentiableAt (by simp)) (hp x hx)
        (coordPos a.T (dual_pos U _ hx) hh).det_pos.ne' ?_) r
      rw [← hh,hU,label_inverse v F z hv k hd _ hx]
      change _ = (entries (fderiv ℝ (Weight.grad v F z k) (liftPoint a.T a.q₀ x)))⁻¹
      rw [Weight.hessian v F z k hv dk _ hx]
    exact DFunLike.congr_fun eq.fderiv_eq (axis c)
  rw [eu, quotient_det _ _ _ _ (hp w hw) (jet_flux_diff hv dk hd H ha u hw)]
#print axioms interior_det
end FluxJet
end PolarVolumes.LocalLift
