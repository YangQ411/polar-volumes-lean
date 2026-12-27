import Results.LevelDensity
import Results.GaussTrace
import Results.InducedConnection

noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U)

open Levi.Kaehler

theorem chart_einstein {t : W} (ht : t ∈ cylinder) (hu : 2 * c.choose (P.write t) = 1) :
    LinkEinstein (c.choose ∘ P.write) (eulerMap (P.velocities z)) t := by
  have hs (x : W) (hx : x ∈ cylinder) : ContDiffAt ℝ ∞ (c.choose ∘ P.write) x :=
    (c.choose_spec.2.2.2.2.2 P x hx).1
  have h := open_cylinder.eventually_mem ht
  exact level_ricci _ (h.mono (fun x hx => (hs x hx).of_le (by simp)))
    (h.mono (fun x hx => (c.choose_spec.2.2.2.2.2 P x hx).2.2.2.2.2.1))
    (h.mono (fun x hx => (P.chart_radial_metric z c.choose hs c.choose_spec.2.2.1
      c.choose_spec.2.1 x hx).1))
    (h.mono (fun x hx => P.radial_df z c.choose hs c.choose_spec.2.2.1 x hx))
    hu (c.choose_spec.2.2.2.2.2 P t ht).2.2.2.2.2.2

variable (e : Coord ≃L[ℝ] Domain)

theorem lift_unit (x : Domain) :
    2 * c.choose (P.write (liftChart c cov hp P a e x)) = 1 := by
  rw [lift_write]
  exact ((chart c cov hp P a).symm (e.symm x)).property

theorem lift_tangent (x : Domain) :
    LinearMap.range (fderiv ℝ (liftChart c cov hp P a e) x).toLinearMap =
    Kaehler.tangent (c.choose ∘ P.write) (liftChart c cov hp P a e x) := by
  let L := liftChart c cov hp P a e
  let T := fderiv ℝ L x
  let F := c.choose ∘ P.write
  have hx := lift_cyl c cov hp P a e x
  have hs (y : W) (hy : y ∈ cylinder) : ContDiffAt ℝ ∞ F y :=
    (c.choose_spec.2.2.2.2.2 P y hy).1
  have h₀ : F ∘ L = fun _ => (1:ℝ)/2 := by
    funext t
    change c.choose (P.write (liftChart c cov hp P a e t)) = _
    linarith [lift_unit c cov hp P a e t]
  have hz := fderiv_comp x ((hs _ hx).differentiableAt (by simp)) (lift_diff c cov hp P a e x)
  rw [h₀] at hz
  have hi : LinearMap.range T.toLinearMap ≤ Kaehler.tangent F (L x) := by
    rintro _ ⟨v,rfl⟩
    have h := DFunLike.congr_fun hz v
    simp only [fderiv_fun_const,ContinuousLinearMap.comp_apply] at h
    exact h.symm
  have hdim := tangent_dim (f:=F) (z:=L x) (eulerMap (P.velocities z))
    ((P.radial_df z c.choose hs c.choose_spec.2.2.1 _ hx).trans (lift_unit c cov hp P a e x))
  apply Submodule.eq_of_le_of_finrank_eq hi
  rw [hdim,LinearMap.finrank_range_of_inj (show Function.Injective T.toLinearMap from
    lift_injective c cov hp P a e x)]
  simp [Domain,Plane,Space,Module.finrank_prod]

theorem lift_einstein (x : Domain) :
    LinkEinstein (c.choose ∘ P.write) (eulerMap (P.velocities z))
      (liftChart c cov hp P a e x) :=
  chart_einstein c P (lift_cyl c cov hp P a e x) (lift_unit c cov hp P a e x)

theorem lift_extension (x : Domain) {V Y : W → W}
    (hV : DifferentiableAt ℝ V (liftChart c cov hp P a e x))
    (hY : DifferentiableAt ℝ Y (liftChart c cov hp P a e x))
    (he : (V ∘ liftChart c cov hp P a e) =ᶠ[𝓝 x] (Y ∘ liftChart c cov hp P a e))
    (u : Kaehler.tangent (c.choose ∘ P.write) (liftChart c cov hp P a e x)) :
    induced (c.choose ∘ P.write) (eulerMap (P.velocities z)) u.val V
      (liftChart c cov hp P a e x) =
    induced (c.choose ∘ P.write) (eulerMap (P.velocities z)) u.val Y
      (liftChart c cov hp P a e x) := by
  have h := he.fderiv_eq (𝕜:=ℝ)
  have hd := lift_diff c cov hp P a e x
  rw [fderiv_comp x hV hd,fderiv_comp x hY hd] at h
  have hu := (le_of_eq (lift_tangent c cov hp P a e x).symm) u.property
  obtain ⟨v,hv⟩ := hu
  have ht := DFunLike.congr_fun h v
  simp only [ContinuousLinearMap.comp_apply] at ht
  change fderiv ℝ (liftChart c cov hp P a e) x v = u.val at hv
  rw [hv] at ht
  have hw : V (liftChart c cov hp P a e x) = Y (liftChart c cov hp P a e x) := he.eq_of_nhds
  rw [induced,induced,along,along,ht,hw]

#print axioms lift_extension
#print axioms lift_einstein
#print axioms lift_tangent
end PolarVolumes.Analytic.LinkIntegral
