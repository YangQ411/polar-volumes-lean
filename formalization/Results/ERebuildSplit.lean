import Results.EGeoRefBase
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

namespace Rebuild
open Transverse.Label
variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

def regularPart (v : ι → Vec) (F : Fan ι) (z y : Plane) : ℝ :=
  dot (Reference.offsetGrad F z) y - Reference.offset v z y + ∑ i, (ℓ v z y i - 1)

include hv in
theorem split_reference (z : Plane) (y : Plane) (hy : y ∈ interior (body v z)) :
    3 * (dot (Reference.g v F z y) y - Reference.u v z y) =
      regularPart v F z y - ∑ i, Real.log (ℓ v z y i) := by
  have hr := congrArg Real.log (exp_identity v F z hv (Reference.offset v z)
    (fun _ => Reference.offsetGrad F z) hy)
  have hp : 0 < ∏ i, ℓ v z y i := Finset.prod_pos fun i _ => signs v F z hv hy i
  rw [Real.log_exp,Real.log_mul hp.ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_prod (fun i _ => (signs v F z hv hy i).ne')] at hr
  rw [regularPart,Reference.exact_scale]
  simp only [Reference.g,dot,Pi.smul_apply,smul_eq_mul] at hr ⊢
  linarith

def changeGrad (F : Fan ι) (z : Plane) (R : ι → ℝ) :=
  (1/3:ℝ) • ∑ i, Real.log (R i) • normal F z i

include hv in
theorem split_shift {q y : Plane} (hy : y ∈ interior (body v z))
    (R : ι → ℝ) (hp : ∀ i, 0 < R i) (he : ∀ i, ℓ v z q i = ℓ v z y i * R i) :
    Reference.g v F z q = Reference.g v F z y + changeGrad F z R ∧
    ∑ i, Real.log (ℓ v z q i) = ∑ i, Real.log (ℓ v z y i) + ∑ i, Real.log (R i) := by
  have hlog (i) : Real.log (ℓ v z q i) = Real.log (ℓ v z y i) + Real.log (R i) := by
    rw [he,Real.log_mul (signs v F z hv hy i).ne' (hp i).ne']
  constructor
  · unfold Reference.g G changeGrad
    rw [← smul_add,add_right_comm,← Finset.sum_add_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [hlog,← add_assoc,add_smul]
  · simp_rw [hlog,Finset.sum_add_distrib]

#print axioms split_shift
#print axioms split_reference
end Rebuild
end PolarVolumes.LocalLift
