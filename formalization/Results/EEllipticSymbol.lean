import Results.EGeoChartB
import Results.EEllipticEquation
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

open FluxJet
theorem pde_smooth (C : ChartBlock) (g : Z4 → ℝ) (r ε d : ℝ) (p : Z4 × ChartJet)
    (hc : ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) p.1)
    (hg : ContDiffAt ℝ ∞ g p.1) :
    ContDiffAt ℝ ∞ (localPDE C g r ε d) p :=
  (contDiffAt_const.add (chartP_smooth C p hc)).sub (source_smooth g r ε d p hg)

theorem pde_symbol (C : ChartBlock) (g : Z4 → ℝ) (r ε d : ℝ) (p : Z4 × ChartJet)
    (hc : ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) p.1)
    (hg : ContDiffAt ℝ ∞ g p.1)
    (H : Lifted.Hess Z4) (hs : ∀ a b, H a b = H b a) :
    fderiv ℝ (localPDE C g r ε d) p (0,0,0,H) =
      ∑ i, ∑ j, chartB C p i j * H (axis i) (axis j) := by
  let b : Z4 × ChartJet := (0,0,0,H)
  let l := fun t : ℝ => p + t • b
  have hl : HasDerivAt l b 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add p
  have h0 : l 0 = p := by simp [l]
  have ha := ((pde_smooth C g r ε d p hc hg).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have hb := ((chartP_smooth C p hc).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm
  have he : localPDE C g r ε d ∘ l = fun t => (1:ℝ) + (chartP C ∘ l) t - sourceTerm g r ε d p := by
    funext t
    have hx : sourceTerm g r ε d (l t) = sourceTerm g r ε d p := by
      change Real.exp (d - r * (p.2.1 + t • (0:ℝ)) - ε * g (p.1 + t • (0:Z4))) = _
      simp [sourceTerm]
    rw [Function.comp_apply,localPDE,hx]
    rfl
  rw [he] at ha
  exact (ha.unique ((hb.const_add 1).sub_const (sourceTerm g r ε d p))).trans
    (chartP_deriv C p hc H hs)

#print axioms pde_symbol
end PolarVolumes.LocalLift
