import Results.EGeoRefAxis
import Results.EImplicitSmooth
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


theorem local_move (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hd : ∀ y ∈ body v z, refRegular v F z y)
    (V : Barrier (body v z)) (hV : V.g = Reference.g v F z)
    {q : Plane} (hq : q ∈ body v z) :
    ∀ᶠ p in 𝓝 (q,(0:Plane)), admitsStep V p := by
  let B (r : (Plane × Plane) × Plane) := (q + r.1.1,r.2)
  let G (r : (Plane × Plane) × Plane) := refIncrement v F z (B r).1 (B r).2 - r.1.2
  have hB : ContDiff ℝ ∞ B := by unfold B; fun_prop
  have hB₀ : B 0 = (q,0) := by simp [B]
  have hs : ∀ᶠ r in 𝓝 (0 : (Plane × Plane) × Plane), ContDiffAt ℝ ∞ G r := by
    have hb : Tendsto B (𝓝 0) (𝓝 (q,0)) := hB₀ ▸ hB.continuous.tendsto 0
    filter_upwards [hb.eventually (move_regular (hd q hq))] with r hr
    exact ((increment_smooth hr.1 hr.2).comp r hB.contDiffAt).sub
      (contDiffAt_snd.comp r contDiffAt_fst)
  have hi : (fderiv ℝ G 0 ∘L ContinuousLinearMap.inr ℝ (Plane × Plane) Plane).IsInvertible := by
    have ha := (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    let L := ContinuousLinearMap.inr ℝ (Plane × Plane) Plane
    have hu : HasFDerivAt (G ∘ L) (fderiv ℝ G 0 ∘L L) 0 :=
      (show HasFDerivAt G (fderiv ℝ G 0) (L 0) by simpa using ha).comp 0 L.hasFDerivAt
    have he : G ∘ L = refIncrement v F z q := by
      ext x i
      simp [G,L,B]
    rw [he] at hu
    rw [hu.unique (increment_closed hv hd V hq)]
    exact ⟨ContinuousLinearEquiv.refl ℝ Plane,rfl⟩
  obtain ⟨u,hu,huc,hue,_⟩ := Lifted.smooth_implicit G (by simp [G,B]) hs hi
  let c (p : Plane × Plane) := (p.1 - q,p.2)
  let A (p : Plane × Plane) := (p.1,u (c p))
  have hc : ContDiff ℝ ∞ c := by unfold c; fun_prop
  have hc₀ : Tendsto c (𝓝 (q,0)) (𝓝 0) := by simpa [c] using! hc.continuous.tendsto (q,0)
  have hA₀ : Tendsto A (𝓝 (q,0)) (𝓝 (q,0)) := by
    simpa [hu,A] using! (continuousAt_fst.tendsto.prodMk_nhds (huc.tendsto.comp hc₀))
  have he : ∀ᶠ p in 𝓝 (q,(0:Plane)), ContDiffAt ℝ ∞ (Function.uncurry (refMove v F z) ∘ A) p ∧
      (p.1 ∈ interior (body v z) →
        (Function.uncurry (refMove v F z) ∘ A) p = V.q (V.g p.1 + p.2)) := by
    filter_upwards [hc₀.eventually hue,hA₀.eventually (move_regular (hd q hq))] with p hp hreg
    have hA : ContDiffAt ℝ ∞ A p := contDiffAt_fst.prodMk (hp.1.comp p hc.contDiffAt)
    refine ⟨(move_smooth hreg.1).comp p hA,?_⟩
    intro hx
    have hj : refIncrement v F z p.1 (u (c p)) = p.2 := by
      have hy := hp.2
      simpa [G,B,c,sub_eq_zero] using hy
    obtain ⟨hm,hh⟩ := refIncrement_eq hv hx hreg.2
    change refMove v F z p.1 (u (c p)) = _
    rw [hV,← hj,← hh,← hV,V.left _ hm]
  filter_upwards [he,eventually_eventually_nhds.mpr he] with p hp hx
  exact ⟨_,hp.1,hx.mono (fun _ h => h.2)⟩

#print axioms local_move
end FluxJet
end PolarVolumes.LocalLift
