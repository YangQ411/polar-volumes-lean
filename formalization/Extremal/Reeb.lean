import Extremal.Minimum
import Extremal.Mean
import Extremal.Radial
noncomputable section
open Set MeasureTheory P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open scoped ENNReal Real Matrix ContDiff Classical
namespace Extremal
set_option maxHeartbeats 2400000
set_option maxRecDepth 2000
open Geo Geo.Transport Geo.Forward P3A Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped Topology Manifold
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 700000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)

open Fwd.Warp
variable {W : Finset (Z 3)} {L : P6.Dual}

theorem minimum :
    let _ := h.action
    let _ := h.coneAction
    Geometry (h.μ d) b W →
    (∀ i p, p ∈ region (Vol.chart D i).target → ∀ u : E 3,
      div (d.conn i) (negJ h d i u) p = 2 * L u) →
    Balanced (Mass.cm ν) (h.μ d) W L b (ν univ).toReal := by
  let _ := h.action
  let _ := h.coneAction
  let _ := h.inhabited
  let _ := h.compact
  let _ : BorelSpace M := ⟨h.volume.borel_eq⟩
  let _ := h.volume.finite
  dsimp only
  intro H hd
  have gb : Good W b := by
    intro v hv hn
    exact H.out.link.reeb v (by rw [H.out.link.cone];exact hv) hn
  have eb := radial h d H b gb
  have e (y : M) : 2 * h.μ d (inclusion y) b = 1 := by
    rw [H.reeb,H.unit];norm_num
  simp only [e,one_pow,inv_one,integral_const,smul_eq_mul,mul_one] at eb
  refine ⟨eb,?_⟩
  intro u hu hl
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 6)
  rw [eb,radial h d H u hu]
  have hr := mean h d L hd H.cont u
  rw [hl,show (2:ℝ)*3 = 6 by norm_num] at hr
  apply mean_bound (fun y => 2 * h.μ d (inclusion y) u) _ (ray_pos H hu) hr
  exact continuous_const.mul ((H.cont.comp (continuous_const.prodMk continuous_id)).clm_apply continuous_const)
end Extremal
#print axioms Extremal.minimum