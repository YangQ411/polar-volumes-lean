import Results.EExpoLevi
import Results.EGeoRefForce
import Results.EGeoCompat
import Results.EExpoComplex
import Results.OpenRatio
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 33000
set_option synthInstance.maxHeartbeats 480000

namespace Expo
open OpenPath
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)


include H ha in
theorem extend_scalar (U : Barrier (body v z))
    (p q : X0 (A.weight α) id) (w : A.ZeroSpace α)
    (he : ∀ x : A.Site, A.point x ∈ interior (body v z) →
      val p x = (1 + descend w (A.point x)) * val q x) :
    ∀ x : A.Site, val p x = (1 + descend w (A.point x)) * val q x := by
  rintro ⟨i,x,hx⟩
  obtain ⟨s,hs,a,hu,hp⟩ := H.1 i
  change A.U i = domain a.T a.q₀ s at hu
  have hm : MapsTo (A.proj i) (A.U i) (body v z) := fun x hx =>
    (FluxJet.chart_mem H i x (subset_closure hx)).2.self_of_nhds
  have hc : Continuous (A.proj i) := by rw [hp]; exact (lift_smooth _ _).continuous
  have hi : s ∩ sector a.T a.q₀ ⊆ body v z := by
    rw [Patch.sector_eq v z a.patch s a.corner_in]
    exact inter_subset_right
  have hh : EqOn (fun y => val p (A.coord i y))
      (fun y => (1 + descend w (A.proj i y)) * val q (A.coord i y)) (A.U i) := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ (A.op i) (field_cont p.val i ha)
      ((continuousOn_const.add ((H.descent ha w).comp hc.continuousOn hm)).mul
        (field_cont q.val i ha))
    rw [hu]
    filter_upwards [pull_ae a.T a.q₀ hs hi (Oscillation.ae_inside U.convex),
      ae_restrict_mem (domain_open a.T a.q₀ hs).measurableSet] with y hy hy'
    have hxy : y ∈ A.U i := by rwa [hu]
    change val p (A.coord i y) = (1 + descend w (A.proj i y)) * val q (A.coord i y)
    rw [A.coord_in _ _ hxy]
    exact he ⟨i,y,hxy⟩ (by rwa [Cover.point,hp])
  have he' := hh hx
  dsimp only at he'
  rw [A.coord_in _ _ hx] at he'
  exact he'

include H ha in
theorem extend_blocks (U : Barrier (body v z))
    (G : OpenPath.Block (X0 (A.weight α) id))
    (D : OpenPath.Block (A.TwoSpace α →L[ℝ] X0 (A.weight α) id))
    (u : A.TwoSpace α) (w : A.ZeroSpace α)
    (he : ∀ x : A.Site, A.point x ∈ interior (body v z) →
      determinant (plus (atSite G x) (atInc D u x)) =
        (1 + descend w (A.point x)) * determinant (atSite G x)) :
    ∀ x : A.Site, determinant (plus (atSite G x) (atInc D u x)) =
        (1 + descend w (A.point x)) * determinant (atSite G x) := by
  let Y : OpenPath.Block (X0 (A.weight α) id) :=
    ⟨G.a + D.a u,G.d + D.d u,G.c + D.c u,G.e + D.e u⟩
  have hh (x) : atSite Y x = plus (atSite G x) (atInc D u x) := rfl
  have ht := extend_scalar H ha U (detField Y) (detField G) w
  simp only [detField_val,hh] at ht
  exact ht he

#print axioms extend_blocks
end Expo
end PolarVolumes.LocalLift
