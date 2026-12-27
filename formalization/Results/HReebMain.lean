import Results.HReebInvariant
import Results.HReebVelocity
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


open Flow Comparison Transfer

/-- Intrinsic contact criterion in five-dimensional level coordinates.
The kernel of the one-form carries a nondegenerate exterior derivative.
The unique Reeb field is the metric dual of this form and differentiates the actual orbit. -/
def ContactInChart : Prop :=
  let L := liftChart c cov hp P a e
  let ξ := levelXi c cov hp P a e
  let α := levelEta c cov hp P a e
  let G := levelMetric c cov hp P a e
  ContDiff ℝ ∞ ξ ∧ (∀ u, ContDiff ℝ ∞ (fun x => α x ![u])) ∧
  (∀ x, fderiv ℝ L x (ξ x) = Complex.I • P.eulerField z (L x)) ∧
  (∀ x u, α x ![u] = G x (ξ x) u) ∧
  (∀ x, G x (ξ x) (ξ x) = 1) ∧
  (∀ x u, (α x ![u] = 1 ∧ ∀ w, extDeriv α x ![u,w] = 0) ↔ u = ξ x) ∧
  (∀ x u, u ≠ 0 → α x ![u] = 0 →
    ∃ w, α x ![w] = 0 ∧ extDeriv α x ![u,w] = 2 * G x u u ∧ 0 < extDeriv α x ![u,w]) ∧
  (∀ (l : UnitLevel c.choose) (s : ℝ),
    orbit c.choose c.choose_spec.2.1 z s l ∈ (chart c cov hp P a).source →
    let γ := fun t => e (chart c cov hp P a (orbit c.choose c.choose_spec.2.1 z t l))
    HasDerivAt γ (ξ (γ s)) s)

def ContactOverlap (b : U) (g : Coord ≃L[ℝ] Domain) : Prop :=
  ∀ x ∈ valid c cov hp P Q a e b,
  let A := switch c cov hp P Q a e b g
  fderiv ℝ A x (levelXi c cov hp P a e x) = levelXi c cov hp Q b g (A x) ∧
  (∀ u, levelEta c cov hp P a e x ![u] =
    levelEta c cov hp Q b g (A x) ![fderiv ℝ A x u]) ∧
  (∀ u w, extDeriv (levelEta c cov hp P a e) x ![u,w] =
    extDeriv (levelEta c cov hp Q b g) (A x) ![fderiv ℝ A x u,fderiv ℝ A x w])

def ContactAction (b : U) (g : Coord ≃L[ℝ] Domain) : Prop :=
  let act := chartAction c cov hp P Q a e b g
  (∀ s x, unitAction c cov hp P a e (radians s) x ∈ (chart c cov hp Q b).source →
    ContDiffAt ℝ ∞ (fun p : Space × Domain => act (radians p.1) p.2) (s,x)) ∧
  (∀ t x, unitAction c cov hp P a e t x ∈ (chart c cov hp Q b).source →
    let A := act t
    (∀ u w, levelMetric c cov hp P a e x u w =
      levelMetric c cov hp Q b g (A x) (fderiv ℝ A x u) (fderiv ℝ A x w)) ∧
    fderiv ℝ A x (levelXi c cov hp P a e x) = levelXi c cov hp Q b g (A x) ∧
    (∀ u, levelEta c cov hp P a e x ![u] =
      levelEta c cov hp Q b g (A x) ![fderiv ℝ A x u]))

/-- The compact action on the very same unit hypersurface, in radians.
The lattice criterion tests identity of transformations on the whole level. -/
def ContactTorus : Prop :=
  let act := action c.choose c.choose_spec.2.1
  let O := orbit c.choose c.choose_spec.2.1 z
  Topology.IsClosedEmbedding act ∧
  (∀ t s l, act (t+s) l = act t (act s l)) ∧
  (∀ l, act 0 l = l) ∧
  Function.Surjective radians ∧
  (∀ s, (∀ l, act (radians s) l = l) ↔ ∀ i, ∃ k : ℤ, s i = 2*π*k) ∧
  (∀ s, O s = act (radians (s • direction z))) ∧
  (∀ t s l, O (t+s) l = O t (O s l)) ∧
  (∀ l, O 0 l = l) ∧
  (∀ P a e, ContactInChart c cov hp P a e) ∧
  (∀ P Q a e b g, ContactOverlap c cov hp P Q a e b g ∧
      ContactAction c cov hp P Q a e b g)

/-- The original effective action gives the metric Reeb flow on every chart. -/
theorem contact_torus {σ : Reduction.Splitting v} (h : EquivariantBridge σ) :
    ContactTorus c cov hp := by
  refine ⟨effective c.choose_spec.2.1 c.choose_spec.2.2.2.1 h,
    unit_add c,unit_zero c,radians_surjective,unit_period c h,orbit_radians c,
    orbit_add _,orbit_zero _,?_,?_⟩
  · intro P a e
    exact ⟨levelXi_smooth c cov hp P a e,eta_coefficient_smooth c cov hp P a e,
      levelXi_lift c cov hp P a e,levelXi_dual c cov hp P a e,levelXi_unit c cov hp P a e,
      levelXi_unique c cov hp P a e,contact_horizontal c cov hp P a e,
      level_orbit_derivative c cov hp P a e⟩
  intro P Q a e b g
  refine ⟨?_,action_smooth_at c cov hp P Q a e b g,?_⟩
  · intro x hx
    exact ⟨levelXi_overlap c cov hp P Q a e b g hx,levelEta_overlap c cov hp P Q a e b g hx,
      levelEta_d_overlap c cov hp P Q a e b g hx⟩
  intro t x hx
  exact ⟨unit_isometry c cov hp P Q a e b g t x hx,
    unit_Xi c cov hp P Q a e b g t x hx,unit_eta c cov hp P Q a e b g t x hx⟩

#print axioms contact_torus
end PolarVolumes.Analytic.LinkIntegral
