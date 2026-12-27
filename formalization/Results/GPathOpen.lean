import Results.GPathSolved
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

open Continuation
variable {ι I : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)


variable (hz : z ∈ interior F.body)
variable (T : PathData (body v z) φ₀ p₀) {A : Cover I Z4 Plane} {α : ℝ}
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (hr : EntropyReference height hv T.target φ₀ p₀)

theorem OpenAt.second_near {k : Plane → Plane} {f : Plane → ℝ} {p : Plane → Plane}
    {t c : ℝ} (ho : OpenAt height hv T A α k f p .second t c) :
    ∀ᶠ s in 𝓝[Ico (0:ℝ) 1] t, PathIISolved height hv T s := by
  obtain ⟨L,Q,n,a,g,B,C,_,_,_,_,u,_,hs⟩ := ho
  have ht : Tendsto (fun s => s - t) (𝓝[Ico (0:ℝ) 1] t) (𝓝[permitted .second t] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hl : ContinuousAt (fun s : ℝ => s-t) t := continuousAt_id.sub continuousAt_const
      simpa using (hl.continuousWithinAt (s:=Ico (0:ℝ) 1)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with s h
      change t + (s - t) ∈ Ico (0:ℝ) 1
      rwa [add_sub_cancel]
  filter_upwards [ht.eventually hs] with s h
  obtain ⟨_,_,_,_,_,_,_,hp,hn,he,hR⟩ := h
  refine ⟨_,_,c+(u (s-t)).2,hp,hn,?_,hR⟩
  rw [add_sub_cancel] at he
  exact he

include hz H ha hl hr in
theorem path_II_relatively_open [Finite I] [Nonempty ι] {t : ℝ}
    (ht : t ∈ Ico (0:ℝ) 1) (hx : PathIISolved height hv T t) :
    ∀ᶠ s in 𝓝[Ico (0:ℝ) 1] t, PathIISolved height hv T s := by
  obtain ⟨f,p,c,_,hn,he,h,k,dh,dk,hd,hf,hp⟩ := hx
  subst f p
  have hu := smooth_admissible_open height hv hz T h k dh dk hd H ha hl hr .second 0 t c ht
  simp only [sub_zero] at hu
  exact OpenAt.second_near height hv T (hu hn he)


theorem path_II_initial_interval (hj : Junction height hv T A) :
    ∃ b ∈ Ioo (0:ℝ) 1, Icc 0 b ⊆ pathIISet height hv T := by
  obtain ⟨f,p,_,_,_,_,_,k,hu⟩ := hj
  have h := OpenAt.second_near height hv T (hu (1/2) (by norm_num) (by norm_num))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp h
  let b := min (ε/2) (1/2)
  have hb : b ∈ Ioo (0:ℝ) 1 := ⟨by unfold b; positivity,
    (min_le_right _ _).trans_lt (by norm_num)⟩
  refine ⟨b,hb,?_⟩
  intro t ht
  have h1 := ht.2.trans_lt hb.2
  refine ⟨⟨ht.1,h1.le⟩,he ⟨?_,ht.1,h1⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  exact ht.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))

#print axioms path_II_relatively_open
#print axioms path_II_initial_interval
end PolarVolumes.LocalLift
