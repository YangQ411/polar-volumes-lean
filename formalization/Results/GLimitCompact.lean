import Results.FMetricRelation
import Results.GLimitBounds
import Results.GLimitPDE
import Results.FCompactMain
import Results.GCompactRegular
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


namespace PathCompact
open Expo OpenPath Schauder
variable {V : Set Z4} {φ ρ : Z4 → ℝ} {f : ℕ → Z4 → ℝ} {t c : ℕ → ℝ}
    {m C t₀ c₀ : ℝ}


/-- In a fixed coordinate domain one common ultralimit solves the smooth
determinant equation. The unknown part can be evaluated on the quotient. -/
theorem compact_equation_II
    (hl : UniformLipII)
    (hV : IsOpen V) (hm : 0 < m) (hC : 0 < C)
    (hφ : ∀ y ∈ V, ContDiffAt ℝ ∞ φ y ∧ ContDiffAt ℝ ∞ ρ y ∧
      0 < determinant (complexHess φ y))
    (ht : ∀ n, t n ∈ Icc (0:ℝ) 1)
    (he : ∀ n, ∀ y ∈ V, let H := complexHess (f n) y
      ContDiffAt ℝ ∞ (f n) y ∧ |f n y - φ y| ≤ C ∧
      m ≤ H.a ∧ m ≤ determinant H ∧ blockTrace H ≤ C ∧
      Real.log (determinant H) = Real.log (determinant (complexHess φ y)) +
        ρ y - 3*t n*(f n y - φ y) + c n)
    (l : Ultrafilter ℕ)
    (ht₀ : Tendsto t (l : Filter ℕ) (𝓝 t₀)) (hc₀ : Tendsto c (l : Filter ℕ) (𝓝 c₀))
    (u : Z4 → ℝ)
    (hu : ∀ y ∈ V, u y = limUnder (l : Filter ℕ) (fun n => f n y - φ y)) :
    ∀ x ∈ V, ContDiffAt ℝ ∞ u x ∧ determinant (complexHess (φ + u) x) =
      determinant (complexHess φ x) * Real.exp (ρ x - 3*t₀*u x + c₀) := by
  let g := fun y => limUnder (l : Filter ℕ) (fun n => f n y)
  let r := fun y => Real.log (determinant (complexHess φ y)) + ρ y + 3*t₀*φ y + c₀
  have hj := compact_limit l (local_bounds_II hl hV hm hC hφ ht he)
  have heq : EqOn (φ + u) g V := by
    intro y hy
    have h : Tendsto (fun n => f n y) (l : Filter ℕ) (𝓝 (g y)) :=
      (continuous_fst.tendsto (chartEntries g y)).comp (hj y hy).2.1
    rw [Pi.add_apply,hu y hy,(h.sub (tendsto_const_nhds (x:=φ y))).limUnder_eq,add_sub_cancel]
  have hd (x) (hx : x ∈ V) : 0 < (complexHess g x).a ∧
      determinant (complexHess g x) = Real.exp (Real.log (determinant (complexHess φ x)) + ρ x - 3*t₀*(g x - φ x) + c₀) :=
    limit_det_second l ht₀ hc₀ (hj x hx).2.1 hm (φ:=φ) (ρ:=ρ) (fun n =>
      ⟨(he n x hx).2.2.1,(he n x hx).2.2.2.1,(he n x hx).2.2.2.2.2⟩)
  intro x hx
  have hr (y) (hy : y ∈ V) : ContDiffAt ℝ ∞ r y :=
    (((logdet_smooth (hφ y hy).1 (hφ y hy).2.2).add (hφ y hy).2.1).add
      (contDiffAt_const.mul (hφ y hy).1)).add contDiffAt_const
  have hp (y) (hy : y ∈ V) : determinant (complexHess g y) = Real.exp (r y - 3*t₀*g y) := by
    rw [(hd y hy).2]
    unfold r
    congr 1
    ring
  have hg : ContDiffAt ℝ ∞ g x := second_regular (hj x hx).1 (hj x hx).2.2
    (eventually_of_mem (hV.mem_nhds hx) hr)
    (eventually_of_mem (hV.mem_nhds hx) hp) (hd x hx).1
  have hg' := heq.eventuallyEq_of_mem (hV.mem_nhds hx)
  constructor
  · have hw := (hg.congr_of_eventuallyEq hg').sub (hφ x hx).1
    simpa only [Pi.add_apply, add_sub_cancel_left] using hw
  · rw [complexHess_congr hg',(hd x hx).2]
    rw [← heq hx, Pi.add_apply,add_sub_cancel_left, ← Real.exp_log (hφ x hx).2.2, ← Real.exp_add,
      Real.log_exp]
    congr 1
    ring

#print axioms compact_equation_II
end PathCompact
end PolarVolumes.LocalLift
