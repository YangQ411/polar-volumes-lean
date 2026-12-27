import Results.EGeoInterior
import Results.EGeoPolar
import Results.EGeoPoly
import Results.EGeoCompat
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

open FluxJet RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

/-- The quantitative determinant coefficient on the actual compatible spaces.
The derivative and the quadratic term use the same planar vector field. -/
theorem geometric_quadratic [Finite I] (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z)) (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α) (hL : GeometricOperator v F z k α L) :
    ∃ Q : Lifted.QuadraticMap (A.TwoSpace α) (A.ZeroSpace α),
      ∀ (u : A.TwoSpace α) q, q ∈ interior (body v z) →
        descend (L u) q = (entries (fderiv ℝ (baseFlux (invM v F z k) (jetValue u)) q)).trace ∧
        descend (Q u u) q = (entries (fderiv ℝ (baseFlux (invM v F z k) (jetValue u)) q)).det := by
  let U := Weight.asBarrier v F z h k hv dh dk hd height hk
  choose s hs a hu hp using H.1
  let C := fun i => blockAt (a i) F k
  have hc (i) : SmoothCoeff (closure (A.U i)) (C i) := by
    rw [hu i]
    exact block_regular hv dk hd U rfl (a i)
  obtain ⟨B,hB⟩ := ordered_fields H ha hl C hc
  let R (u : A.TwoSpace α) (q : Plane) := entries (fderiv ℝ (baseFlux (invM v F z k) (jetValue u)) q)
  have hb (u : A.TwoSpace α) (x : A.Site) (hx : A.point x ∈ interior (body v z)) :
      val (B u u) x = (R u (A.point x)).det := by
    rw [hB, Cover.point, hp]
    rw [Cover.point,hp] at hx
    exact interior_det hv dk hd U rfl H ha u (a x.i) x.x hx
  have hm (u : A.TwoSpace α) : ∀ x y : A.Site, A.point x = A.point y →
      val (B u u) x = val (B u u) y :=
    interior_match H U.convex ha (B u u) (fun q => (R u q).det) (hb u)
  obtain ⟨Q,hQ⟩ := descend_quadratic A.point B hm
  refine ⟨Q,?_⟩
  intro u q hq
  obtain ⟨x,rfl⟩ := show q ∈ range A.point from H.2.symm ▸ interior_subset hq
  refine ⟨?_, (descend_site (Q u u) x).trans ((hQ u x).trans (hb u x hq))⟩
  rw [Cover.point,hL u x.i (a x.i) (hs x.i) (hu x.i) (hp x.i) x.x x.hx,hp]
  rw [Cover.point,hp] at hq
  exact lift_formula hv dk hd U rfl H ha u (a x.i) x.x hq

#print axioms geometric_quadratic
end PolarVolumes.LocalLift
