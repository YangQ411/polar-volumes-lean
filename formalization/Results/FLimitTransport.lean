import Results.FLimitRatio
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


theorem transport_inverse {K : Set Plane} (T : Target K)
    (U V : Barrier K) {Y : Plane → Plane} (hY : ContDiff ℝ ∞ Y)
    (h : ∀ x, Y (U.q x) = V.q x)
    (m : ℝ) (hm : 0 < m) (hr : ∀ x, m ≤ jacobian V.q x / jacobian U.q x) :
    ∃ Z : Plane → Plane, (∀ x ∈ K, ContDiffAt ℝ ∞ Z x) ∧
      (MapsTo Z K K) ∧ ∀ x, Z (V.q x) = U.q x := by
  have hb : BijOn Y (interior K) (interior K) := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      rw [← U.left _ hx,h]
      exact V.mem _
    · intro x hx y hy he
      have e : V.q (U.g x) = V.q (U.g y) := by
        rw [← h,← h,U.left _ hx,U.left _ hy,he]
      have eu : U.g x = U.g y := V.primal.injective e
      rw [← U.left _ hx,← U.left _ hy,eu]
    · intro x hx
      exact ⟨U.q (V.g x),U.mem _,(h _).trans (V.left _ hx)⟩
  have hpre : ∀ x ∈ K, Y x ∈ interior K → x ∈ interior K := by
    intro x hx hy
    have : (𝓝[interior K] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [Seeley.interior_dense T]; exact hx)
    have hc : ContinuousAt (U.q ∘ V.g ∘ Y) x :=
      U.differentiable_q _ |>.continuousAt |>.comp
        (((V.smooth _ hy).continuousAt).comp hY.continuous.continuousAt)
    have he : (U.q ∘ V.g ∘ Y) =ᶠ[𝓝[interior K] x] id := by
      filter_upwards [self_mem_nhdsWithin] with y hy'
      have ht : Y y = V.q (U.g y) := by rw [← h,U.left _ hy']
      simp only [Function.comp_apply,ht,V.right,U.left _ hy',id_eq]
    have eq : U.q (V.g (Y x)) = x :=
      tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (s:=interior K))).congr' he.symm)
    rw [← eq]
    exact U.mem _
  have hY' : ∀ x ∈ K, ContDiffAt ℝ ∞ Y x := fun _ _ => hY.contDiffAt
  have hh : Y ∘ U.q = V.q := funext h
  have hd := transport_positive T U.primal hY' m hm (by rw [hh]; exact hr)
  have b := Seeley.boundary_bijective T hb hpre hY' hd
  obtain ⟨Z,hZ,hl,hr⟩ := Seeley.inverse_smooth T.compact hY' hd b
  refine ⟨Z,hZ,?_,fun x => ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := b.surjOn hx
    rwa [hl hy]
  · rw [← h,hl (interior_subset (U.mem _))]

#print axioms transport_inverse
end PolarVolumes.LocalLift
