import Results.EinsteinSection
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ENNReal Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U)
    (e : Coord ≃L[ℝ] Domain)

/-- Components in the radial and five link directions in a real product frame. -/
def radialFrame : (Fin 1 ⊕ Index) → ℝ × Domain
  | .inl _ => (1,0)
  | .inr i => (0,frame i)

def radialMetric (r : ℝ) (x : Domain) (u w : ℝ × Domain) : ℝ :=
  let C := coneAction (P.velocities z)
  let L := liftChart c cov hp P a e
  let A := fderiv ℝ C (r,L x)
  normalizedMetric (c.choose ∘ P.write) (C (r,L x))
    (A (u.1,fderiv ℝ L x u.2)) (A (w.1,fderiv ℝ L x w.2))

theorem radialMetric_eq {r : ℝ} (hr : 0 < r) (x : Domain) (u w : ℝ × Domain) :
    radialMetric c cov hp P a e r x u w =
    u.1 * w.1 + r^2 * levelMetric c cov hp P a e x u.2 w.2 := by
  exact P.chart_cone_splitting z c.choose (fun t ht => (c.choose_spec.2.2.2.2.2 P t ht).1)
    c.choose_spec.2.2.1 c.choose_spec.2.1 (lift_cyl c cov hp P a e x)
    (lift_unit c cov hp P a e x) hr (realization c cov hp P a e x u.2).property
    (realization c cov hp P a e x w.2).property u.1 w.1

def radialGram (r : ℝ) (x : Domain) : Matrix (Fin 1 ⊕ Index) (Fin 1 ⊕ Index) ℝ :=
  Matrix.of fun i j => radialMetric c cov hp P a e r x (radialFrame i) (radialFrame j)

theorem radialGram_eq {r : ℝ} (hr : 0 < r) (x : Domain) :
    radialGram c cov hp P a e r x = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ)
      0 0 (r^2 • levelGram c cov hp P a e x) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hij : i = j := Subsingleton.elim _ _
      subst j
      simp [radialGram,radialMetric_eq c cov hp P a e hr,radialFrame,levelMetric]
    | inr j => simp [radialGram,radialMetric_eq c cov hp P a e hr,radialFrame,levelMetric]
  | inr i =>
    cases j <;> simp [radialGram,radialMetric_eq c cov hp P a e hr,radialFrame,levelMetric,levelGram]

/-- The exponent five comes from the determinant of the induced cone metric.
This computation is valid even at an exceptional orbit of the torus action. -/
theorem radialGram_density {r : ℝ} (hr : 0 < r) (x : Domain) :
    Real.sqrt (radialGram c cov hp P a e r x).det =
      r^5 * levelWeight c cov hp P a e x := by
  rw [radialGram_eq c cov hp P a e hr, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,one_mul,Matrix.det_smul,levelWeight_eq]
  rw [show Fintype.card Index = 5 by simp [Index],← pow_mul,mul_comm (2:ℕ) 5,pow_mul,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]

#print axioms radialGram_density

end PolarVolumes.Analytic.LinkIntegral
