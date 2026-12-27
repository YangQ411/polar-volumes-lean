import Results.EPolygonMain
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

def PathISolved (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀) (t : ℝ) : Prop :=
  ∃ (f : Plane → ℝ) (p : Plane → Plane) (c : ℝ),
    Primal (body v z) f p ∧ Normalized f φ₀ p₀ ∧ First φ₀ p p₀ t c ∧
    Reconstructed height hv T.target f p

def pathISet := {t ∈ Icc (0:ℝ) 1 | PathISolved height hv T t}

theorem OpenAt.first_near {k : Plane → Plane} {f : Plane → ℝ} {p : Plane → Plane}
    {t c : ℝ} (ho : OpenAt height hv T A α k f p .first t c) :
    ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t, PathISolved height hv T s := by
  obtain ⟨L,Q,n,a,g,B,C,_,_,_,_,u,_,hs⟩ := ho
  have ht : Tendsto (fun s => s - t) (𝓝[Icc (0:ℝ) 1] t) (𝓝[permitted .first t] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hl : ContinuousAt (fun s : ℝ => s-t) t := continuousAt_id.sub continuousAt_const
      simpa using (hl.continuousWithinAt (s:=Icc (0:ℝ) 1)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with s h
      change t + (s - t) ∈ Icc (0:ℝ) 1
      rwa [add_sub_cancel]
  filter_upwards [ht.eventually hs] with s h
  obtain ⟨_,_,_,_,_,_,_,hp,hn,he,hR⟩ := h
  refine ⟨_,_,c+(u (s-t)).2,hp,hn,?_,hR⟩
  rw [add_sub_cancel] at he
  exact he

include hz H ha hl hr in
theorem path_I_relatively_open [Finite I] [Nonempty ι] {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hx : PathISolved height hv T t) :
    ∀ᶠ s in 𝓝[Icc (0:ℝ) 1] t, PathISolved height hv T s := by
  obtain ⟨f,p,c,_,hn,he,h,k,dh,dk,hd,hf,hp⟩ := hx
  subst f p
  have hu := smooth_admissible_open height hv hz T h k dh dk hd H ha hl hr .first 0 t c ht
  simp only [sub_zero] at hu
  exact OpenAt.first_near height hv T (hu hn he)

include hz H ha hl hr in
theorem path_I_start [Finite I] [Nonempty ι] : PathISolved height hv T 0 := by
  obtain ⟨dh,dk,hd,b,hf,hp⟩ := hr
  have hu := smooth_admissible_open height hv hz T (fun _ => 0) (fun _ => 0)
    dh dk hd H ha hl ⟨dh,dk,hd,b,hf,hp⟩ .first b 0 0 (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  have h1 := T.start
  have hu' := hu
  dsimp only at hu'
  rw [← hf,← hp] at hu'
  exact (OpenAt.first_near height hv T (hu' h1.2 h1.1)).self_of_nhdsWithin
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)

#print axioms path_I_start
#print axioms path_I_relatively_open
end PolarVolumes.LocalLift
