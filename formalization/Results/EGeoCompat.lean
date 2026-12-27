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

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

theorem interior_match (H : Genuine v z A) (hcv : Convex ℝ (body v z)) (ha : 0 < α)
    (G : X0 (A.weight α) id) (f : Plane → ℝ)
    (he : ∀ x : A.Site, A.point x ∈ interior (body v z) → val G x = f (A.point x))
    (x y : A.Site) (e : A.point x = A.point y) : val G x = val G y := by
  obtain ⟨i,x,hx⟩ := x
  obtain ⟨j,y,hy⟩ := y
  obtain ⟨s,hs,a,hu,hp⟩ := H.1 i
  obtain ⟨t,ht,b,hu',hp'⟩ := H.1 j
  change A.U i = domain a.T a.q₀ s at hu
  change A.U j = domain b.T b.q₀ t at hu'
  have hca := field_cont (A:=A) G.val i ha
  have hcb := field_cont (A:=A) G.val j ha
  have hsa := Patch.sector_eq v z a.patch s a.corner_in
  have hsb := Patch.sector_eq v z b.patch t b.corner_in
  change A.proj i x = A.proj j y at e
  rw [hp,hp'] at e
  have h1 (w : Z) (hw : w ∈ A.U i) (h : liftPoint a.T a.q₀ w ∈ interior (body v z)) :
      G.val.val.1 (A.coord i w) = f (liftPoint a.T a.q₀ w) := by
    rw [A.coord_in _ _ hw,← hp]
    exact he ⟨i,w,hw⟩ (by rwa [Cover.point,hp])
  have h2 (w : Z) (hw : w ∈ A.U j) (h : liftPoint b.T b.q₀ w ∈ interior (body v z)) :
      G.val.val.1 (A.coord j w) = f (liftPoint b.T b.q₀ w) := by
    rw [A.coord_in _ _ hw,← hp']
    exact he ⟨j,w,hw⟩ (by rwa [Cover.point,hp'])
  change G.val.val.1 ⟨i,x,hx⟩ = G.val.val.1 ⟨j,y,hy⟩
  rw [← A.coord_in _ _ hx,← A.coord_in _ _ hy]
  rw [hu] at hx hca h1
  rw [hu'] at hy hcb h2
  have ht' : liftPoint a.T a.q₀ x ∈ t := by rw [e]; exact hy
  rw [to_section hcv hs ht hsa hsb hca hcb h1 h2 hx ht',e]
  exact (to_section hcv ht ht hsb hsb hcb hcb h2 h2 hy hy).symm

#print axioms interior_match
end FluxJet
end PolarVolumes.LocalLift
