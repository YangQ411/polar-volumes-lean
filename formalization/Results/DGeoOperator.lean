import Results.DGeoFields
import Results.DGeoCompare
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

open RadialJet

/-- Every genuine finite cover carries the bounded differential operator.
Its value is independent of the choice of chart, representative, and
presentation of the same chart. -/
theorem geometric_operator [Finite I] (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z)) (H : Genuine v z A) (ha : 0 < α) (hl : α < 1) :
    ∃ L : A.TwoSpace α →L[ℝ] A.ZeroSpace α, GeometricOperator v F z k α L := by
  let U := Weight.asBarrier v F z h k hv dh dk hd height hk
  choose s hs a hu hp using H.1
  let C := fun i => blockAt (a i) F k
  have hc (i) : SmoothCoeff (closure (A.U i)) (C i) := by
    rw [hu i]
    exact block_regular hv dk hd U rfl (a i)
  obtain ⟨G,B,hG,hB⟩ := fields H ha hl C hc
  have eq (u : A.TwoSpace α) (x : A.Site) :
      G.val.1 x (u.val.2.1.val.1 x) + B.val.1 x (u.val.2.2.val.1 x) =
        action (a x.i) F k u x.x := by
    rw [evaluate ha C hc hG hB u x,hp x.i]
    rfl
  have hmatch (u : A.TwoSpace α) (x y : A.Site) (e : A.point x = A.point y) :
      G.val.1 x (u.val.2.1.val.1 x) + B.val.1 x (u.val.2.2.val.1 x) =
      G.val.1 y (u.val.2.1.val.1 y) + B.val.1 y (u.val.2.2.val.1 y) := by
    rw [eq,eq]
    exact action_match hv dk hd U rfl H ha u (a x.i) (a y.i)
      (hs _) (hs _) (hu _) (hp _) (hu _) (hp _) x.hx y.hx e
  obtain ⟨L,hL⟩ := OpenPath.cover_operator A α G B hmatch
  refine ⟨L,?_⟩
  intro u i t b ht ht' hp' w hw
  let x : A.Site := ⟨i,w,hw⟩
  have he := action_match hv dk hd U rfl H ha u (a i) b (hs i) ht
    (hu i) (hp i) ht' hp' hw hw rfl
  have e : LocalLift.descend (L u) (A.proj i w) = action b F k u w :=
    (descend_site (L u) x).trans ((hL u x).trans ((eq u x).trans he))
  rw [e,hp']
  rfl

#print axioms geometric_operator
end PolarVolumes.LocalLift
