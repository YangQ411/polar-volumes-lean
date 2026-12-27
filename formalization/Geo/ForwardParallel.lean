import Geo.ForwardNormal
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

open Levi Levi.Kaehler
open scoped ComplexOrder
variable {M K Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    {D : K → OpenPartialHomeomorph M Coord}
    {g : K → P2Q.Field} {ξ : K → Domain → Domain}
    {a : C(Reduction.T,C(M,M))}
    {E : (Ioi (0:ℝ) × M) ≃ₜ Y}
    {B : K → OpenPartialHomeomorph Y W}
    {f : K → W → ℝ} {A₀ : K → W → W}
    {L : K → ℝ × Domain → W} {l : K → Domain → W}
    (hm : ChartMetric D g) (hc : Fwd.ConeCharts D g ξ a E B f A₀ L l)
    (i : K) {p : R}

def pulledJ (L : R → W) : ComplexField Domain := fun x =>
  let T := fderiv ℝ L x
  T.inverse.comp (Levi.J.comp T)

section general
variable {F : R → W} (inv : (fderiv ℝ F p).IsInvertible)
include inv in
theorem pushedJ (v : R) : fderiv ℝ F p (pulledJ F p v) = Complex.I • fderiv ℝ F p v := by
  exact (inv.inverse_apply_eq.mp
    (show (fderiv ℝ F p).inverse (Complex.I • fderiv ℝ F p v) = pulledJ F p v from rfl)).symm

include inv in
theorem pulledJSmooth (hf : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (pulledJ F) p := by
  have hT := hf.fderiv_right (m:=∞) (by simp)
  have hI := inv.contDiffAt_map_inverse.comp p hT
  exact hI.clm_comp (contDiffAt_const.clm_comp hT)

include inv in
theorem pulledJSq (v : R) : pulledJ F p (pulledJ F p v) = -v := by
  have inj : Function.Injective (fderiv ℝ F p) := by
    obtain ⟨e,he⟩ := inv
    rw [← he]
    exact e.injective
  apply inj
  rw [pushedJ inv,pushedJ inv,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]

include inv in
theorem pulledJDeriv (hf : ContDiffAt ℝ ∞ F p)
    (he : ∀ᶠ q in 𝓝 p, (fderiv ℝ F q).IsInvertible) (u v : R) :
    fderiv ℝ F p (fderiv ℝ (fun q => pulledJ F q v) p u) +
      fderiv ℝ (fderiv ℝ F) p u (pulledJ F p v) =
      Complex.I • fderiv ℝ (fderiv ℝ F) p u v := by
  have d := ((hf.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e := ((pulledJSmooth inv hf).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v p)
  have eq : (fun q => fderiv ℝ F q (pulledJ F q v)) =ᶠ[𝓝 p]
      fun q => Levi.J (fderiv ℝ F q v) :=
    he.mono fun _ hi => pushedJ hi _
  have hh := (d.clm_apply e).unique
    ((Levi.J.hasFDerivAt.comp p (d.clm_apply (hasFDerivAt_const v p))).congr_of_eventuallyEq eq)
  have hh' := congrArg (fun b : R →L[ℝ] W => b u) hh
  rw [e.fderiv]
  simpa only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply,zero_apply,map_zero,zero_add] using! hh'
end general

include hm hc in
theorem parallel (i : K) :
    Parallel (Vol.chart D i).target (g i) (levi (warped (g i))) (pulledJ (L i)) := by
  refine ⟨fun p hp => pulledJSmooth (normalPull hm hc i hp.1).invert
    (normalPull hm hc i hp.1).smooth,
    fun p hp => pulledJSq (normalPull hm hc i hp.1).invert,?_,?_⟩
  · intro p hp u v
    have h := normalPull hm hc i hp.1
    have hJ := (hc.2.2.1 i _ (hc.2.2.2.1 i _ hp.1 p.2).2.1).2.2.2.2.1.1
    change warped (g i) p _ _ = warped (g i) p _ _
    rw [← h.isometry.self_of_nhds,← h.isometry.self_of_nhds,pushedJ h.invert,
      pushedJ h.invert,hJ]
  · intro p hp u v
    have h := normalPull hm hc i hp.1
    have hinj : Function.Injective (fderiv ℝ (L i) p) := by
      obtain ⟨e,he⟩ := h.invert
      rw [← he]
      exact e.injective
    have he : ∀ᶠ q in 𝓝 p, (fderiv ℝ (L i) q).IsInvertible :=
      Eventually.mono (continuousAt_fst (Ioi_mem_nhds hp.1)) fun _ hq => (normalPull hm hc i hq).invert
    apply hinj
    rw [map_add,pushedJ h.invert,normalTransport hm hc i hp.1,normalTransport hm hc i hp.1,
      ← add_assoc,pulledJDeriv h.invert h.smooth he,pushedJ h.invert,smul_add]
    simp only [Christoffel,Matrix.mulVec_smul]


include hc in
theorem potential (hp : 0 < p.1) : f i (L i p) = p.1 ^ 2 / 2 := by
  have h := hc.2.2.2.1 i _ hp p.2
  have eq := (hc.2.2.1 i _ h.2.1).2.1
  rw [h.2.2.1 hp,E.symm_apply_apply] at eq
  change p.1 ^ 2 = 2 * f i (L i p) at eq
  linarith

include hc in
theorem dpotential (hp : 0 < p.1) (u : R) :
    fderiv ℝ (f i) (L i p) (fderiv ℝ (L i) p u) = p.1 * u.1 := by
  have h := hc.2.2.2.1 i _ hp p.2
  have hd := ((hc.2.2.1 i _ h.2.1).1.differentiableAt (by simp)).hasFDerivAt.comp p
    (h.1.differentiableAt (by simp)).hasFDerivAt
  have e : f i ∘ L i =ᶠ[𝓝 p] (fun q => q.1 ^ 2 / 2) :=
    Eventually.mono (continuousAt_fst (Ioi_mem_nhds hp)) fun _ hq => potential hc i hq
  have d := (((hasFDerivAt_fst (𝕜:=ℝ) (p:=p)).pow 2).const_smul (1/2:ℝ)).congr_of_eventuallyEq
    (show f i ∘ L i =ᶠ[𝓝 p] (fun q => (1/2:ℝ) • q.1^2) from e.mono fun q eq => by rw [eq]; change q.1 ^ 2 / 2 = (1/2:ℝ) * q.1^2; ring)
  have eq := congrArg (fun T : R →L[ℝ] ℝ => T u) (hd.unique d)
  simp [div_eq_mul_inv] at eq
  rw [eq]
  ring

include hm hc in
theorem radialAtOne (x : Domain) :
    fderiv ℝ (L i) (leaf x) rad = A₀ i (L i (leaf x)) := by
  have hp : 0 < (leaf x).1 := one_pos
  have h := normalPull hm hc i hp
  apply h.dst.eq_of_pair
  intro w
  have onto : Function.Surjective (fderiv ℝ (L i) (leaf x)) := by
    obtain ⟨e,he⟩ := h.invert
    rw [← he]
    exact e.surjective
  obtain ⟨u,rfl⟩ := onto w
  rw [h.isometry.self_of_nhds,(hc.2.2.1 i (L i (leaf x)) (hc.2.2.2.1 i _ hp x).2.1).2.2.2.1,
      dpotential hc i hp,warp_eval]
  simp [G,rad,leaf]

include hm hc in
theorem xiAtOne (x : Domain) :
    Fwd.Warp.xi (pulledJ (L i)) x = ξ i x := by
  have hp : 0 < (leaf x).1 := one_pos
  have h := normalPull hm hc i hp
  have inj : Function.Injective (fderiv ℝ (L i) (leaf x)) := by
    obtain ⟨e,he⟩ := h.invert
    rw [← he]
    exact e.injective
  suffices hh : pulledJ (L i) (leaf x) rad = hor (ξ i x) by
    exact congrArg Prod.snd hh
  apply inj
  have he : (L i ∘ leaf) = l i := funext fun t => (hc.2.2.2.2.1 i t).1
  rw [pushedJ h.invert,radialAtOne hm hc,← diffLeaf (h.smooth.differentiableAt (by simp)),
    he,(hc.2.2.2.2.1 i x).2.2.1,show L i (leaf x) = l i x from congrFun he x]

end Geo.Forward
#print axioms Geo.Forward.parallel
