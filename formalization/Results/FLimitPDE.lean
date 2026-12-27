import Results.EExpoActual
import Results.FLimitLip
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


theorem logdet_smooth {x : Z4} (h : ContDiffAt ℝ ∞ φ x)
    (hp : 0 < determinant (complexHess φ x)) :
    ContDiffAt ℝ ∞ (fun y => Real.log (determinant (complexHess φ y))) x := by
  have hd := (h.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)
  let L := wirtinger (axis (0,0)) (axis (0,1)) (axis (1,0)) (axis (1,1))
  have he (l : Lifted.Hess Z4 →L[ℝ] ℝ) := l.contDiff.contDiffAt.comp x hd
  have hs : SmoothBlock (complexHess φ) x := ⟨he L.a,he L.d,he L.c,he L.e⟩
  exact hs.det.log hp.ne'

theorem limit_det_equation (l : Ultrafilter ℕ) {g : Z4 → ℝ} {x : Z4}
    (ht : Tendsto t (l : Filter ℕ) (𝓝 t₀)) (hc : Tendsto c (l : Filter ℕ) (𝓝 c₀))
    (h : Tendsto (fun n => chartEntries (f n) x) (l : Filter ℕ) (𝓝 (chartEntries g x)))
    (hm : 0 < m)
    (he : ∀ n, let H := complexHess (f n) x
      m ≤ H.a ∧ m ≤ determinant H ∧ Real.log (determinant H) =
        Real.log (determinant (complexHess φ x)) + t n * ρ x + c n) :
    0 < (complexHess g x).a ∧ determinant (complexHess g x) =
      Real.exp (Real.log (determinant (complexHess φ x)) + t₀ * ρ x + c₀) := by
  let L := wirtinger (axis (0,0)) (axis (0,1)) (axis (1,0)) (axis (1,1))
  have hu : Tendsto (fun n => (chartEntries (f n) x).2.2) (l : Filter ℕ) (𝓝 (chartEntries g x).2.2) := (continuous_snd.snd.tendsto (chartEntries g x)).comp h
  have htend (D : Lifted.Hess Z4 →L[ℝ] ℝ) := (D.continuous.tendsto _).comp hu
  have ha : Tendsto (fun n => (complexHess (f n) x).a) (l : Filter ℕ)
      (𝓝 (complexHess g x).a) := htend L.a
  have hd : Tendsto (fun n => determinant (complexHess (f n) x)) (l : Filter ℕ)
      (𝓝 (determinant (complexHess g x))) :=
    (((ha.mul (htend L.d)).sub ((htend L.c).pow 2)).sub ((htend L.e).pow 2))
  refine ⟨hm.trans_le (ge_of_tendsto ha (Eventually.of_forall fun n => (he n).1)),
    tendsto_nhds_unique hd ?_⟩
  refine ((tendsto_const_nhds.add (ht.mul tendsto_const_nhds)).add hc).rexp.congr' ?_
  filter_upwards with n
  change Real.exp (_ + _ * _ + _) = determinant (complexHess (f n) x)
  rw [← (he n).2.2,Real.exp_log (hm.trans_le (he n).2.1)]

#print axioms logdet_smooth
#print axioms limit_det_equation
end PathCompact
end PolarVolumes.LocalLift
