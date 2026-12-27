import Geo.Transport
import Geo.ForwardLink
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
noncomputable section
namespace Geo.Forward
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Fwd.Warp
open MeasureTheory Set TopologicalSpace Filter
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 3000

section general
variable {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ E]

theorem smoothCLM {L : B → E →L[ℝ] F} {z : B}
    (h : ∀ u, ContDiffAt ℝ ∞ (fun p => L p u) z) : ContDiffAt ℝ ∞ L z := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  exact fun u => (h u).contDiffWithinAt

theorem dualInv (f : E →L[ℝ] E →L[ℝ] ℝ) (hp : ∀ x, x ≠ 0 → 0 < f x x) : f.IsInvertible := by
  have hd : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    simp
  have inj : Function.Injective f.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    refine eq_bot_iff.mpr fun x hx => ?_
    change f x = 0 at hx
    change x = 0
    by_contra hn
    have h := hp x hn
    simp [hx] at h
  have sur : Function.Surjective f.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hd).mp inj
  exact ⟨(LinearEquiv.ofBijective f.toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv,rfl⟩

def lowered (d : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let d' : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := d.flip
  let e : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp d'
  LinearMap.toContinuousLinearMap {
    toFun := fun u => (1/2:ℝ) • (d u + d' u - e u)
    map_add' := by
      intro u v
      ext a b
      simp [map_add,smul_eq_mul]
      ring
    map_smul' := by
      intro t v
      ext a b
      simp [map_smul,smul_eq_mul]
      ring }

def levi (g : Metric E) : Conn E := fun p =>
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (g p).inverse).comp (lowered (fderiv ℝ g p))

variable {H : Metric E} {z : E}

theorem lower_eval (g : Metric E) (p u v w : E) :
    lowered (fderiv ℝ g p) u v w = (1/2:ℝ) *
      (fderiv ℝ g p u v w + fderiv ℝ g p v u w - fderiv ℝ g p w u v) := rfl

theorem levi_eval (g : Metric E) (p u v : E) :
    levi g p u v = (g p).inverse (lowered (fderiv ℝ g p) u v) := rfl

theorem smoothLevi (hg : ContDiffAt ℝ ∞ H z) (hp : ∀ x, x ≠ 0 → 0 < H z x x) :
    ContDiffAt ℝ ∞ (levi H) z := by
  have hi : ContDiffAt ℝ ∞ (fun y => (H y).inverse) z :=
    (dualInv _ hp).contDiffAt_map_inverse.comp z hg
  have hd := hg.fderiv_right (m:=∞) (by simp)
  apply smoothCLM
  intro u
  apply smoothCLM
  intro v
  simp only [levi_eval]
  apply hi.clm_apply
  apply smoothCLM
  intro w
  simp only [lower_eval]
  have hh (a b c : E) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ H y a b c) z :=
    ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact contDiffAt_const.mul (((hh u v w).add (hh v u w)).sub (hh w u v))

omit [FiniteDimensional ℝ E] in
theorem dmetric (hg : DifferentiableAt ℝ H z) (u v w : E) :
    fderiv ℝ (fun y => H y v w) z u = fderiv ℝ H z u v w := by
  rw [((hg.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).clm_apply (hasFDerivAt_const w z)).fderiv]
  simp

theorem pairLevi (hp : ∀ x, x ≠ 0 → 0 < H z x x) (u v w : E) :
    H z (levi H z u v) w = (1/2:ℝ) *
      (fderiv ℝ H z u v w + fderiv ℝ H z v u w - fderiv ℝ H z w u v) := by
  have e := (dualInv _ hp).inverse_apply_eq.mp (levi_eval H z u v).symm
  exact congrArg (fun l : E →L[ℝ] ℝ => l w) e.symm

structure MetricAt (H : Metric E) (z : E) : Prop where
  smooth : ContDiffAt ℝ ∞ H z
  sym : ∀ᶠ p in 𝓝 z, ∀ u v, H p u v = H p v u
  pos : ∀ u, u ≠ 0 → 0 < H z u u

namespace MetricAt
variable (h : MetricAt H z)
include h in
theorem dsym (x y w : E) :
    fderiv ℝ H z x y w = fderiv ℝ H z x w y := by
  have eq : (fun p => H p y w) =ᶠ[𝓝 z] fun p => H p w y :=
    h.sym.mono fun _ hs => hs y w
  have d := h.smooth.differentiableAt (by simp)
  rw [← dmetric d,← dmetric d,eq.fderiv_eq]

include h in
theorem eq_of_pair {v w : E} (e : ∀ u, H z v u = H z w u) : v = w := by
  by_contra hn
  have t := h.pos _ (sub_ne_zero.mpr hn)
  rw [map_sub (H z),ContinuousLinearMap.sub_apply,e,sub_self] at t
  exact lt_irrefl _ t

include h in
theorem torsion (u v : E) : levi H z u v = levi H z v u := by
  apply h.eq_of_pair
  intro w
  rw [pairLevi h.pos,pairLevi h.pos,h.dsym w u v]
  ring

include h in
theorem compatible (x y w : E) :
    fderiv ℝ H z x y w = H z (levi H z x y) w + H z y (levi H z x w) := by
  rw [h.sym.self_of_nhds y _,pairLevi h.pos,pairLevi h.pos,h.dsym x w y]
  ring

end MetricAt
end general

abbrev R := ℝ × Domain
def warped (g : P2Q.Field) : Metric R := fun p =>
  let f := ContinuousLinearMap.fst ℝ ℝ Domain
  let d := ContinuousLinearMap.snd ℝ ℝ Domain
  f.smulRight f + p.1^2 • (g p.2).bilinearComp d d

theorem warp_eval (g : P2Q.Field) (p u v : R) : warped g p u v = G g p u v := rfl

variable {M J : Type} [TopologicalSpace M] {D : J → OpenPartialHomeomorph M Coord}
  {g : J → P2Q.Field}

theorem warp_smooth (hm : ChartMetric D g) (i : J) (z : R) :
    ContDiffAt ℝ ∞ (warped (g i)) z := by
  apply smoothCLM
  intro u
  apply smoothCLM
  intro v
  simp only [warp_eval,G]
  exact contDiffAt_const.add ((contDiffAt_fst.pow 2).mul
    ((hm.2.2.1 i u.2 v.2).contDiffAt.comp z contDiffAt_snd))

theorem warp_metric (hm : ChartMetric D g) (i : J) {p : R} (hp : 0 < p.1) :
    MetricAt (warped (g i)) p := by
  refine ⟨warp_smooth hm i p,Eventually.of_forall ?_,?_⟩
  · intro q u v
    rw [warp_eval,warp_eval,G,G,hm.2.2.2.1 i _ u.2 v.2,mul_comm u.1]
  · intro u hu
    rw [warp_eval,G]
    by_cases h : u.2 = 0
    · have hx : u.1 ≠ 0 := fun he => hu (Prod.ext he h)
      rw [h,map_zero,mul_zero,add_zero]
      exact mul_self_pos.mpr hx
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos (pow_pos hp 2) (hm.2.2.2.2.1 i _ _ h))

theorem warpedCone (hm : ChartMetric D g) (i : J) :
    Cone (Vol.chart D i).target (g i) (levi (warped (g i))) := by
  refine ⟨(Vol.chart D i).open_target,?_,fun _ _ => hm.2.2.2.1 i _,fun _ _ => hm.2.2.2.2.1 i _,
    fun _ hp => smoothLevi (warp_smooth hm i _) (warp_metric hm i hp.1).pos,
    fun _ hp => (warp_metric hm i hp.1).torsion,?_⟩
  · intro x _
    exact smoothCLM fun u => smoothCLM fun v => (hm.2.2.1 i u v).contDiffAt
  · intro p hp x y w
    have hd := warp_metric hm i hp.1
    exact (dmetric (hd.smooth.differentiableAt (by simp)) x y w).trans (hd.compatible x y w)
end Geo.Forward
#print axioms Geo.Forward.warpedCone

