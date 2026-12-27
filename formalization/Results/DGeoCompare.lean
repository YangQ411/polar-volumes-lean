import Results.DGeoInterior
import Results.DGeoSection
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

def blockAt {s : Set Plane} (a : LiftDomain v z s) (F : Fan ι) (k : Plane → Plane) :=
  inverseBlock (remainder v F z a.T a.q₀ a.i a.j k)

def action {s : Set Plane} (a : LiftDomain v z s) (F : Fan ι) (k : Plane → Plane)
    (u : A.TwoSpace α) := divergence (blockAt a F k) (jetValue u ∘ liftPoint a.T a.q₀)

variable (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {k : Plane → Plane}
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)

include hv dk hd hU in
theorem block_regular {s : Set Plane} (a : LiftDomain v z s) :
    SmoothCoeff (closure (domain a.T a.q₀ s)) (blockAt a F k) := by
  intro x hx
  have hy := a.valid hx
  exact smoothInverse _ x (a.patch.smooth dk F ⟨hy,y_quadrant _⟩)
    (a.patch.positive hv dk hd U hU x hy)

include hv dk hd hU in
theorem action_cont (ha : 0 < α) (u : A.TwoSpace α) {s : Set Plane} (a : LiftDomain v z s)
    {i : I} (hu : A.U i = domain a.T a.q₀ s) (hp : A.proj i = liftPoint a.T a.q₀) :
    ContinuousOn (action a F k u) (domain a.T a.q₀ s) := by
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
  apply ContinuousAt.continuousWithinAt
  unfold action divergence
  apply ContDiffAt.continuousAt (𝕜:=ℝ) (n:=0)
  exact ContDiffAt.sum fun j _ =>
    ((he j).fderiv_right (m:=0) (by simp)).clm_apply
      (contDiffAt_const (c:=axis j))

include hv dk hd hU in
theorem action_match (H : Genuine v z A) (ha : 0 < α) (u : A.TwoSpace α)
    {s t : Set Plane} (a : LiftDomain v z s) (b : LiftDomain v z t)
    (hs : IsOpen s) (ht : IsOpen t)
    {i j : I} (hu : A.U i = domain a.T a.q₀ s) (hp : A.proj i = liftPoint a.T a.q₀)
    (hu' : A.U j = domain b.T b.q₀ t) (hp' : A.proj j = liftPoint b.T b.q₀)
    {x y : Z} (hx : x ∈ A.U i) (hy : y ∈ A.U j) (he : A.proj i x = A.proj j y) :
    action a F k u x = action b F k u y := by
  have hca := action_cont hv dk hd U hU ha u a hu hp
  have hcb := action_cont hv dk hd U hU ha u b hu' hp'
  have hsa := Patch.sector_eq v z a.patch s a.corner_in
  have hsb := Patch.sector_eq v z b.patch t b.corner_in
  rw [hu] at hx
  rw [hu'] at hy
  rw [hp,hp'] at he
  have ht' : liftPoint a.T a.q₀ x ∈ t := by rw [he]; exact hy
  let f := planarDiv (baseFlux (invM v F z k) (jetValue u))
  have ha' (w : Z) (_ : w ∈ domain a.T a.q₀ s) (hw : liftPoint a.T a.q₀ w ∈ interior (body v z)) :
      action a F k u w = f (liftPoint a.T a.q₀ w) := lift_formula hv dk hd U hU H ha u a w hw
  have hb' (w : Z) (_ : w ∈ domain b.T b.q₀ t) (hw : liftPoint b.T b.q₀ w ∈ interior (body v z)) :
      action b F k u w = f (liftPoint b.T b.q₀ w) := lift_formula hv dk hd U hU H ha u b w hw
  rw [to_section U.convex hs ht hsa hsb hca hcb ha' hb' hx ht',he]
  exact (to_section U.convex ht ht hsb hsb hcb hcb hb' hb' hy hy).symm

#print axioms action_match
end RadialJet
end PolarVolumes.LocalLift
