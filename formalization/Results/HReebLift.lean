import Results.EinsteinSection
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory Dynamics
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 440000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)


def levelEta (x : Domain) : Domain [⋀^Fin 1]→L[ℝ] ℝ :=
  let L := liftChart c cov hp P a e
  (eta (c.choose ∘ P.write) (L x)).compContinuousLinearMap (fderiv ℝ L x)

theorem levelEta_apply (x u : Domain) :
    levelEta c cov hp P a e x ![u] =
      eta (c.choose ∘ P.write) (liftChart c cov hp P a e x)
        ![fderiv ℝ (liftChart c cov hp P a e) x u] := rfl

theorem levelEta_d (x u w : Domain) :
    let L := liftChart c cov hp P a e
    extDeriv (levelEta c cov hp P a e) x ![u,w] =
      extDeriv (eta (c.choose ∘ P.write)) (L x)
        ![fderiv ℝ L x u, fderiv ℝ L x w] := by
  intro L
  have hf := (c.choose_spec.2.2.2.2.2 P (L x) (lift_cyl c cov hp P a e x)).1
  have hη : DifferentiableAt ℝ (eta (c.choose ∘ P.write)) (L x) :=
    (dc_cont (n:=1) (hf.of_le (by simp))).differentiableAt (by simp) |>.const_smul (4:ℝ)
  have hh := extDeriv_pullback hη ((lift_smooth c cov hp P a e).contDiffAt (x:=x)) (by simp)
  change extDeriv (fun t => (eta (c.choose ∘ P.write) (L t)).compContinuousLinearMap
    (fderiv ℝ L t)) x ![u,w] = _
  rw [hh,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

def levelXi (x : Domain) : Domain :=
  let t := liftChart c cov hp P a e x
  (realization c cov hp P a e x).symm ⟨Complex.I • P.eulerField z t,
    ((coordinate_reeb c cov hp P a e x _).mpr rfl).1⟩

theorem levelXi_lift (x : Domain) :
    let L := liftChart c cov hp P a e
    fderiv ℝ L x (levelXi c cov hp P a e x) = Complex.I • P.eulerField z (L x) := by
  intro L
  rw [← realization_apply]
  unfold levelXi
  simp only [LinearEquiv.apply_symm_apply]
  rfl

theorem levelXi_dual (x u : Domain) :
    levelEta c cov hp P a e x ![u] =
      levelMetric c cov hp P a e x (levelXi c cov hp P a e x) u := by
  let L := liftChart c cov hp P a e
  have hs (t : W) (ht : t ∈ cylinder) := (c.choose_spec.2.2.2.2.2 P t ht).1
  have ha := lift_cyl c cov hp P a e x
  have h := (P.chart_radial_metric z c.choose hs c.choose_spec.2.2.1 c.choose_spec.2.1 _ ha).1
  have hj := metric_J ((hs _ ha).of_le (by simp)) (P.eulerField z (L x))
    (Complex.I • fderiv ℝ L x u)
  rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,h] at hj
  rw [levelEta_apply,eta_eq]
  simp only [levelMetric,levelXi_lift]
  exact (neg_eq_iff_eq_neg.mpr hj.symm)

theorem levelXi_unique (x u : Domain) :
    (levelEta c cov hp P a e x ![u] = 1 ∧
      ∀ w, extDeriv (levelEta c cov hp P a e) x ![u,w] = 0) ↔
        u = levelXi c cov hp P a e x := by
  let L := liftChart c cov hp P a e
  let D := fderiv ℝ L x
  have h (w : Domain) : fderiv ℝ (c.choose ∘ P.write) (L x) (D w) = 0 :=
    (realization c cov hp P a e x w).property
  have he : ReebAt (c.choose ∘ P.write) (L x) (D u) ↔ u = levelXi c cov hp P a e x := by
    refine (coordinate_reeb c cov hp P a e x (D u)).trans ?_
    have hxi : D (levelXi c cov hp P a e x) = Complex.I • P.eulerField z (L x) :=
      levelXi_lift c cov hp P a e x
    rw [← hxi]
    exact (lift_injective c cov hp P a e x).eq_iff
  rw [← he,levelEta_apply]
  constructor
  · rintro ⟨hu,hw⟩
    refine ⟨h u,hu,?_⟩
    intro b hb
    have hm : b ∈ LinearMap.range D.toLinearMap := by
      rw [lift_tangent]
      exact hb
    obtain ⟨w,hw'⟩ := hm
    rw [← hw']
    exact (levelEta_d c cov hp P a e x u w).symm.trans (hw w)
  · intro h'
    exact ⟨h'.2.1, fun w => (levelEta_d c cov hp P a e x u w).trans (h'.2.2 _ (h w))⟩

#print axioms levelXi_unique
#print axioms levelXi_dual
end PolarVolumes.Analytic.LinkIntegral
