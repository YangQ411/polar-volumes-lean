import Geo.Transport
import Geo.ForwardEligible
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

namespace Einstein
variable {s : Set Domain} {g : P2Q.Field} {C : Conn (T Domain)}
  (h : Cone s g C) {p : T Domain} (hp : p ∈ region s)
include h hp

theorem vary (u v w : T Domain) :
    let d := fderiv ℝ (fun q => C q u v) p w
    d.1 = -w.1 * g p.2 u.2 v.2 - p.1 * fderiv ℝ (fun x => g x u.2 v.2) p.2 w.2 ∧
    d.2 = u.1 • ((-(p.1^2)⁻¹ * w.1) • v.2) + v.1 • ((-(p.1^2)⁻¹ * w.1) • u.2) +
      fderiv ℝ (fun y => gamma C y u.2 v.2) p.2 w.2 := by
  let a := hasFDerivAt_fst (𝕜:=ℝ) (p:=p)
  let b := hasFDerivAt_snd (𝕜:=ℝ) (p:=p)
  have dg := ((((h.smooth p.2 hp.2).clm_apply
    (contDiffAt_const (c:=u.2))).clm_apply
    (contDiffAt_const (c:=v.2))).differentiableAt (by simp)).hasFDerivAt.comp p b
  have dy : DifferentiableAt ℝ (fun y => gamma C y u.2 v.2) p.2 :=
    ((diffC h hp.2 (hor u.2) (hor v.2)).snd.comp p.2
      (show DifferentiableAt ℝ leaf p.2 from (differentiableAt_const (c:=(1:ℝ))).prodMk differentiableAt_id))
  have inv := (hasDerivAt_inv hp.1.ne').comp_hasFDerivAt p a
  have dt := ((inv.smul_const v.2).const_smul u.1).add ((inv.smul_const u.2).const_smul v.1)
  have df := ((a.neg.mul dg).prodMk (dt.add (dy.hasFDerivAt.comp p b)))
  have e := df.congr_of_eventuallyEq (show (fun q => C q u v) =ᶠ[𝓝 p] _ by
    filter_upwards [continuousAt_fst (Ioi_mem_nhds hp.1),
      continuousAt_snd (h.opened.mem_nhds hp.2)] with q hq hq'
    exact formula h ⟨hq,hq'⟩ u v)
  dsimp only
  rw [e.fderiv]
  simp
  ring

theorem clm (u v w : T Domain) :
    fderiv ℝ (fun q => C q u v) p w = fderiv ℝ C p w u v := by
  have hd := ((h.regular p hp).differentiableAt (by simp)).hasFDerivAt
  rw [((hd.clm_apply (hasFDerivAt_const u p)).clm_apply (hasFDerivAt_const v p)).fderiv]
  simp

def curvatureMap (h : Cone s g C) (hp : p ∈ region s) (a b : T Domain) :
    T Domain →ₗ[ℝ] T Domain where
  toFun u := coneCurve C p u a b
  map_add' u v := by
    simp only [coneCurve,curve,clm h hp]
    simp only [map_add,add_apply]
    abel
  map_smul' t u := by
    simp only [coneCurve,curve,clm h hp]
    simp only [map_smul,smul_apply,RingHom.id_apply,
      smul_sub,smul_add]

theorem vertical (a b : T Domain) : (coneCurve C p rad a b).1 = 0 := by
  have h₁ := (vary h hp a b rad).1
  have h₂ := (vary h hp rad b a).1
  simp only [coneCurve,curve,Prod.fst_sub,Prod.fst_add,h₁,h₂,formula h hp]
  have hγ : gamma C p.2 0 b.2 = 0 := by simp [gamma,show hor (0:Domain) = 0 by rfl]
  simp [rad,hγ]
  field_simp [hp.1.ne']
  ring

theorem horizontalOnly (u : Domain) (a b : T Domain) :
    (coneCurve C p (hor u) a b).2 =
      curve (gamma C) p.2 u a.2 b.2 - g p.2 a.2 b.2 • u + g p.2 u b.2 • a.2 := by
  have ha (x y : Domain) : gamma C p.2 x y = gamma C p.2 y x :=
    congrArg Prod.snd (h.torsion _ (within hp.2) (hor x) (hor y))
  have h₁ := (vary h hp a b (hor u)).2
  have h₂ := (vary h hp (hor u) b a).2
  simp only [coneCurve,curve,Prod.snd_sub,Prod.snd_add,h₁,h₂,formula h hp]
  have hr := hp.1.ne'
  simp only [hor,zero_smul,add_zero,zero_add,mul_zero,smul_zero]
  have ga (x y z : Domain) : gamma C p.2 x (y+z) = gamma C p.2 x y + gamma C p.2 x z := by
    unfold gamma
    rw [show hor (y+z) = hor y + hor z by simp [hor],map_add,Prod.snd_add]
  have gm (x y : Domain) (t : ℝ) : gamma C p.2 x (t • y) = t • gamma C p.2 x y := by
    unfold gamma
    rw [show hor (t • y) = t • hor y by simp [hor],map_smul,Prod.smul_snd]
  simp only [ga,gm,ha a.2 u]
  apply Prod.ext <;> funext i <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> field_simp [hr] <;> ring

omit h hp in
theorem traceSplit (K : T Domain →ₗ[ℝ] T Domain) (h0 : (K rad).1 = 0) :
    LinearMap.trace ℝ (T Domain) K = LinearMap.trace ℝ Domain (block K) := by
  let a := (LinearMap.fst ℝ ℝ Domain).comp K
  let b := (LinearMap.snd ℝ ℝ Domain).comp K
  let inc := LinearMap.inr ℝ ℝ Domain
  have e : K = a.smulRight rad + inc.comp b := by
    apply LinearMap.ext
    intro u
    simp [a,b,inc,rad]
  conv_lhs => rw [e,map_add,LinearMap.trace_smulRight,LinearMap.trace_comp_comm']
  change (K rad).1 + LinearMap.trace ℝ Domain (block K) = _
  rw [h0,zero_add]

theorem reverse (he : Fwd.Warp.Einstein g C p.2) : Fwd.Warp.RicciFlat C p := by
  intro a b
  obtain ⟨B,hB,tr⟩ := he a.2 b.2
  let K := curvatureMap h hp a b
  let α := (g p.2 b.2).toLinearMap
  have hα (x) : α x = g p.2 x b.2 := h.symm _ hp.2 _ _
  have e : block K = B - α a.2 • LinearMap.id + α.smulRight a.2 := by
    apply LinearMap.ext
    intro u
    change (coneCurve C p (hor u) a b).2 = B u - α a.2 • u + α u • a.2
    rw [horizontalOnly h hp,hB,hα,hα]
  refine ⟨K,fun _ => rfl,?_⟩
  rw [traceSplit K (vertical h hp a b),e,map_add,map_sub,map_smul,LinearMap.trace_smulRight,
    LinearMap.trace_id,tr,hα,Fwd.Warp.dimension]
  norm_num
  ring

end Einstein
end Geo.Forward
#print axioms Geo.Forward.Einstein.reverse

