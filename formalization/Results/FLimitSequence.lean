import Results.FLimitChart
import Results.FLimitRepresentatives
import Results.FLimitDeterminant
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) φ₀ p₀)
    (H : Genuine v z A)

open Expo PathCompact OpenPath

include H in
/-- Sequential closedness for Path I. The local Lipschitz theorem is used
on fixed exponential neighborhoods before passing to any limit. -/
theorem path_I_limit
    (hr : EntropyReference height hv T.target φ₀ p₀)
    (hm : FixedMetric height hv T)
    (hl : UniformLip)
    {t : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    (hs : ∀ n, t n ∈ Icc (0:ℝ) 1 ∧ PathISolved height hv T (t n)) :
    PathISolved height hv T t₀ := by
  have hk := T.target.compact
  obtain ⟨dh,dk,hd,b,hφ,hp⟩ := hr
  let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
  change φ₀ = (fun x => U.ψ x - b) at hφ
  change p₀ = U.q at hp
  subst φ₀ p₀
  have hr : EntropyReference height hv T.target (fun x => U.ψ x - b) U.q :=
    ⟨dh,dk,hd,b,rfl,rfl⟩
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have ht₀ : Tendsto t (l : Filter ℕ) (𝓝 t₀) := ht.mono_left (Ultrafilter.of_le _)
  obtain ⟨w,f,p,c,c₀,hc,h⟩ := first_sequence_data height hv T H hr hm hs l
  let W := fun q => limUnder (l : Filter ℕ) (fun n => w n q)
  have hv' {s : Set Plane} (a : LiftDomain v z s) (ho : IsOpen s)
      (x) (hx : x ∈ domain a.T a.q₀ s) :=
    chart_passage height hv dh dk hd hk b a ho x hx T hm hl w f p t c l t₀ c₀ ht₀ hc
      (fun n => (hs n).1) h
  have hsm : ∀ i, ContDiffOn ℝ ∞ (W ∘ A.proj i) (A.U i) := by
    intro i
    obtain ⟨s,ho,a,hU,hp⟩ := H.1 i
    rw [hp,hU]
    exact fun x hx => (hv' a ho x hx).1.contDiffWithinAt
  have he := first_lift_determinant height hv dh dk hd hk b H W hsm t₀ c₀
    (fun _ {_} a ho hU _ x hx => (hv' a ho x (hU ▸ hx)).2)
  obtain ⟨f',p',h'⟩ := reconstruct_first_limit height hv T H hr W hsm t₀ c₀ he
  exact ⟨f',p',c₀,h'⟩

#print axioms path_I_limit
end PolarVolumes.LocalLift
