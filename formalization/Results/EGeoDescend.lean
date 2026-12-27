import Results.EGeoMain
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

def quadAction {s : Set Plane} (a : LiftDomain v z s) (F : Fan ι) (k : Plane → Plane)
    (u : A.TwoSpace α) (w : Z) :=
  let J := jac (fun x => blockAt a F k x *ᵥ realGrad (jetValue u ∘ liftPoint a.T a.q₀) x) w
  ordered J J

variable (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {k : Plane → Plane}
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)

include hv dk hd hU in
theorem quad_cont (ha : 0 < α) (u : A.TwoSpace α) {s : Set Plane} (a : LiftDomain v z s)
    {i : I} (hu : A.U i = domain a.T a.q₀ s) (hp : A.proj i = liftPoint a.T a.q₀) :
    ContinuousOn (quadAction a F k u) (domain a.T a.q₀ s) := by
  have hj := lifted_c2 u i ha
  have ho := A.op i
  rw [hu,hp] at hj
  rw [hu] at ho
  intro x hx
  have hg := (hj.contDiffAt (ho.mem_nhds hx)).fderiv_right (m:=1) (by norm_num)
  have he (r : Idx) :
      ContDiffAt ℝ 1 (Sobolev.flux (blockAt a F k) (jetValue u ∘ liftPoint a.T a.q₀) r) x := by
    unfold Sobolev.flux Matrix.mulVec dotProduct
    apply ContDiffAt.sum
    intro j _
    exact ((block_regular hv dk hd U hU a x (subset_closure hx) r j).of_le (m:=1) (by simp)).mul
      (hg.clm_apply (contDiffAt_const (c:=axis j)))
  let J := jac (fun x => blockAt a F k x *ᵥ realGrad (jetValue u ∘ liftPoint a.T a.q₀) x)
  have hh (r c) : ContDiffAt ℝ 0 (fun z => J z r c) x :=
    ((he r).fderiv_right (m:=0) (by simp)).clm_apply
      (contDiffAt_const (c:=axis c))
  have hdiag (i) : ContDiffAt ℝ 0 (fun z => diag (J z) i) x := (hh _ _).add (hh _ _)
  exact (((hdiag 0).mul (hdiag 1)).sub (ContDiffAt.sum fun i _ =>
    ContDiffAt.sum fun j _ => (hh (0,i) (1,j)).mul (hh (1,j) (0,i)))).continuousAt.continuousWithinAt

include hv dk hd hU in
theorem quad_chart (H : Genuine v z A) (ha : 0 < α) (u : A.TwoSpace α) (q : A.ZeroSpace α)
    (hq : ∀ p ∈ interior (body v z), descend q p =
      (entries (fderiv ℝ (baseFlux (invM v F z k) (jetValue u)) p)).det)
    {s : Set Plane} (a : LiftDomain v z s) (hs : IsOpen s) {i : I}
    (hu : A.U i = domain a.T a.q₀ s) (hp : A.proj i = liftPoint a.T a.q₀) :
    EqOn (descend q ∘ liftPoint a.T a.q₀) (quadAction a F k u) (domain a.T a.q₀ s) := by
  have hi : s ∩ sector a.T a.q₀ ⊆ body v z := by
    rw [Patch.sector_eq v z a.patch s a.corner_in]
    exact inter_subset_right
  have hm : MapsTo (liftPoint a.T a.q₀) (domain a.T a.q₀ s) (body v z) :=
    fun w hw => hi ⟨hw,in_sector _ _ w⟩
  apply Measure.eqOn_open_of_ae_eq (μ:=volume) ?_ (domain_open _ _ hs)
      ((H.descent ha q).comp (lift_smooth _ _).continuous.continuousOn hm)
      (quad_cont hv dk hd U hU ha u a hu hp)
  filter_upwards [pull_ae a.T a.q₀ hs hi (Oscillation.ae_inside U.convex)] with w hw
  exact (hq _ hw).trans (interior_det hv dk hd U hU H ha u a w hw).symm

#print axioms quad_chart
end FluxJet
end PolarVolumes.LocalLift
