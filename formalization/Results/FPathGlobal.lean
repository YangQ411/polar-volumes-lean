import Results.FCalabiMain
import Results.FMetricLip
import Results.FPathConnected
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

theorem path_I_uniform_lip : PathCompact.UniformLip :=
  Calabi.to_uniform_lip Calabi.interior_estimate

variable (hm : FixedMetric height hv T)
include H hr hm in
theorem path_I_relatively_closed [Finite I] :
    IsClosed (pathISet height hv T) :=
  closed_from_estimate height hv T H hr hm path_I_uniform_lip

include hz H hr hm in
theorem path_I_global_existence [Finite I] [Nonempty ι] :
    pathISet height hv T = Icc (0:ℝ) 1 ∧
    ∀ t ∈ Icc (0:ℝ) 1, PathISolved height hv T t := by
  have e := full_from_estimate height hv hz T H hr hm path_I_uniform_lip
  exact ⟨e,fun t ht => (show t ∈ pathISet height hv T from e.symm ▸ ht).2⟩

include hz H hr hm in
theorem path_I_endpoint [Finite I] [Nonempty ι] :
    ∃ f p, Primal (body v z) f p ∧ Normalized f φ₀ p₀ ∧ First φ₀ p p₀ 1 0 ∧
      Equation f φ₀ p p₀ 0 0 ∧ Reconstructed height hv T.target f p := by
  obtain ⟨f,p,c,hp,hn,he,hR⟩ :=
    (path_I_global_existence height hv hz T H hr hm).2 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨hc,hj⟩ := T.join c f p hp he
  subst c
  exact ⟨f,p,hp,hn,he,hj,hR⟩

def Junction (A : Cover I Z4 Plane) : Prop :=
  ∃ f p, Primal (body v z) f p ∧ Normalized f φ₀ p₀ ∧ First φ₀ p p₀ 1 0 ∧
    Equation f φ₀ p p₀ 0 0 ∧ Reconstructed height hv T.target f p ∧
    ∃ k, ∀ α : ℝ, 0 < α → α < 1 → OpenAt height hv T A α k f p .second 0 0

include hz H hr hm in
theorem path_II_actual_start [Finite I] [Nonempty ι] :
    Junction height hv T A := by
  obtain ⟨f,p,hp,hn,he,hj,hR⟩ := path_I_endpoint height hv hz T H hr hm
  refine ⟨f,p,hp,hn,he,hj,hR,?_⟩
  obtain ⟨h,k,dh,dk,hd,hf,hp'⟩ := hR
  subst f p
  refine ⟨k,?_⟩
  intro α ha hl
  have hu := smooth_admissible_open height hv hz T h k dh dk hd H ha hl hr
    .second 0 0 0 (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)
  simp only [sub_zero] at hu
  exact hu hn hj

#print axioms path_I_global_existence
#print axioms path_I_endpoint
#print axioms path_II_actual_start
end PolarVolumes.LocalLift
