import Results.DGeoRadial
import Results.DGeoSpec
import Results.RealizeDescent
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 17000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

namespace RadialJet
variable (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {k : Plane → Plane}
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)

include hv dk hd in
lemma jet_flux_diff (H : Genuine v z A) (ha : 0 < α) (u : A.TwoSpace α)
    {q : Plane} (hq : q ∈ interior (body v z)) :
    DifferentiableAt ℝ (baseFlux (invM v F z k) (jetValue u)) q := by
  have hu := ((H.interior_c2 hv u ha hq).fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have ht := (inv_smooth v F z k (dk q (interior_subset hq)) (hd q (interior_subset hq))).2
  apply differentiableAt_pi.mpr
  intro i
  change DifferentiableAt ℝ (fun x => ∑ j, invM v F z k x i j * fderiv ℝ (jetValue u) x (Pi.single j 1)) q
  exact DifferentiableAt.fun_sum fun j _ =>
    ((ht i j).differentiableAt (by simp)).mul (hu.clm_apply (differentiableAt_const _))

include hv dk hd hU in
theorem lift_formula (H : Genuine v z A) (ha : 0 < α) (u : A.TwoSpace α)
    {s : Set Plane} (a : LiftDomain v z s)
    (w : Z) (hw : liftPoint a.T a.q₀ w ∈ interior (body v z)) :
    divergence (inverseBlock (remainder v F z a.T a.q₀ a.i a.j k))
        (jetValue u ∘ liftPoint a.T a.q₀) w =
      planarDiv (baseFlux (invM v F z k) (jetValue u)) (liftPoint a.T a.q₀ w) := by
  have he := (isOpen_interior.preimage (lift_smooth a.T a.q₀).continuous).eventually_mem hw
  have hp : (Matrix.diagonal (y w)).det ≠ 0 := by
    rw [← corner_lift a.T a.q₀ w,Matrix.det_diagonal,Fin.prod_univ_two,
      ← (a.patch.matchLabels _).1,← (a.patch.matchLabels _).2]
    exact (mul_pos (Residual.labels_pos v F z _ hw hv a.i)
      (Residual.labels_pos v F z _ hw hv a.j)).ne'
  refine RadialJet.flux_div a.T a.q₀ _ _ _ w ?_ hp (jet_flux_diff hv dk hd H ha u hw) ?_
  · filter_upwards [he] with x hx
    exact (H.interior_c2 hv u ha hx).differentiableAt (by simp)
  filter_upwards [he] with x hx
  change liftPoint a.T a.q₀ x ∈ interior (body v z) at hx
  have hh := a.patch.congruence hv dk U hU _ hx
  rw [corner_lift] at hh
  refine ⟨(coordPos a.T (dual_pos U _ hx) hh).det_pos.ne',?_⟩
  rw [← hh,hU,label_inverse v F z hv k hd _ hx]
  change _ = (entries (fderiv ℝ (Weight.grad v F z k) (liftPoint a.T a.q₀ x)))⁻¹
  rw [Weight.hessian v F z k hv dk _ hx]

#print axioms lift_formula
end RadialJet
end PolarVolumes.LocalLift
