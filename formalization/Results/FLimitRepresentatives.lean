import Results.FLimitPullback
import Results.FPathSolved
import Results.FMetricReal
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


include H in
theorem first_sequence_data (hr : EntropyReference height hv T.target φ₀ p₀)
    (hm : FixedMetric height hv T)
    {t : ℕ → ℝ} (hs : ∀ n, t n ∈ Icc (0:ℝ) 1 ∧ PathISolved height hv T (t n))
    (l : Ultrafilter ℕ) :
    ∃ (w f : ℕ → Plane → ℝ) (p : ℕ → Plane → Plane) (c : ℕ → ℝ) (c₀ : ℝ),
      Tendsto c (l : Filter ℕ) (𝓝 c₀) ∧
      ∀ n, Primal (body v z) (f n) (p n) ∧ Normalized (f n) φ₀ p₀ ∧
        First φ₀ (p n) p₀ (t n) (c n) ∧ Reconstructed height hv T.target (f n) (p n) ∧
        ContDiff ℝ ∞ (w n) ∧ ∀ x, w n (p₀ x) = f n x - φ₀ x := by
  classical
  choose f p c h using fun n => (hs n).2
  choose w hw he using fun n => first_fixed_rep height hv T H hr (h n).1 (h n).2.2.1 (h n).2.2.2
  obtain ⟨M,D,B,R,_,_,_,hctrl⟩ := hm
  have hmem : Metric.closedBall (0:ℝ) D ∈ l.map c := by
    apply Ultrafilter.mem_map.mpr
    refine Eventually.of_forall (f:=(l : Filter ℕ)) fun n => ?_
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact (hctrl _ _ _ _ (hs n).1 (h n).1 (h n).2.1 (h n).2.2.1 (h n).2.2.2).1.1
  obtain ⟨c₀,_,hc⟩ := (isCompact_closedBall (0:ℝ) D).ultrafilter_le_nhds' _ hmem
  exact ⟨w,f,p,c,c₀,hc,fun n => ⟨(h n).1,(h n).2.1,(h n).2.2.1,(h n).2.2.2,hw n,he n⟩⟩

#print axioms first_sequence_data
end PolarVolumes.LocalLift
