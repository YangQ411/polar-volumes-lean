import Fwd.Measure
import QTorus
import QParallel
import QRadial

noncomputable section
namespace Fwd
open P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral
open MeasureTheory Set TopologicalSpace Levi Levi.Kaehler
open PolarVolumes.Reduction.Patch (Coord)
open scoped ENNReal ContDiff Manifold Real Topology Classical
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 42000
set_option synthInstance.maxHeartbeats 900000

/- Local Gauss derivative in arbitrary cone coordinates. A is grad(r²/2).
   The normal projection is I - A ⊗ df / (2f). -/
def LClevel (f : W → ℝ) (A : W → W) (X Z : W → W) (q : W) :=
  let B := along f (X q) Z q
  B - rat f q B • A q

def LCcurve (f : W → ℝ) (A : W → W) (X Y Z : W → W) (q : W) :=
  LClevel f A X (LClevel f A Y Z) q - LClevel f A Y (LClevel f A X Z) q -
    LClevel f A (comm X Y) Z q

def Curvature (f : W → ℝ) (A : W → W) (l : Domain → W)
    (x y w : Domain) (B : Domain →ₗ[ℝ] Domain) :=
  let D := fderiv ℝ l x
  ∀ (u : Domain) (X Y Z : W → W), X (l x) = D u → Y (l x) = D y → Z (l x) = D w →
    DifferentiableAt ℝ X (l x) → DifferentiableAt ℝ Y (l x) → ContDiffAt ℝ 2 Z (l x) →
    TangentAlong f l x Z → D (B u) = LCcurve f A X Y Z (l x)

variable {M K Y : Type} [TopologicalSpace M] [MeasurableSpace M]
  [TopologicalSpace Y]

/-- Intrinsic cone data in compatible local holomorphic coordinates.
    The manifold Y is identified with the positive cone by r=exp(s).
    Neither an integral diagram nor an analytic solver occurs here. -/
def ConeCharts (D : K → OpenPartialHomeomorph M Coord)
    (g : K → P2Q.Field) (ξ : K → Domain → Domain)
    (a : C(Reduction.T,C(M,M)))
    (E : (Ioi (0:ℝ) × M) ≃ₜ Y)
    (B : K → OpenPartialHomeomorph Y W)
    (f : K → W → ℝ) (A : K → W → W)
    (L : K → ℝ × Domain → W) (l : K → Domain → W) : Prop :=
  (∀ q, ∃ i, q ∈ (B i).source) ∧
  (∀ i j t, t ∈ ((B i).symm.trans (B j)).source →
    let T := fun z => B j ((B i).symm z)
    AnalyticAt ℂ T t ∧
    (∀ u w, normalizedMetric (f j) (T t) (fderiv ℝ T t u) (fderiv ℝ T t w) =
      normalizedMetric (f i) t u w) ∧
    (∀ u w, Intrinsic.accelerate (f j) T t u w =
      fderiv ℝ T t (Christoffel (matrix (f i)) t u w))) ∧
  (∀ i t, t ∈ (B i).target →
    ContDiffAt ℝ ∞ (f i) t ∧
    ((E.symm ((B i).symm t)).1.val)^2 = 2 * f i t ∧
    (∀ u : W, u ≠ 0 → 0 < normalizedMetric (f i) t u u) ∧
    (∀ u, normalizedMetric (f i) t (A i t) u = fderiv ℝ (f i) t u) ∧
    ParallelJ (normalizedMetric (f i)) (Christoffel (matrix (f i))) t ∧ RicciFlat (f i) t) ∧
  (∀ i (r : ℝ), 0 < r → ∀ x,
    ContDiffAt ℝ ∞ (L i) (r,x) ∧ L i (r,x) ∈ (B i).target ∧
    (∀ hr : 0 < r, (B i).symm (L i (r,x)) =
      E (⟨r,hr⟩,(D i).symm (modelEquiv.symm x))) ∧
    ∀ (u w : Domain) (s t : ℝ),
      normalizedMetric (f i) (L i (r,x))
        (fderiv ℝ (L i) (r,x) (s,u)) (fderiv ℝ (L i) (r,x) (t,w)) =
      s*t + r^2 * g i x u w) ∧
  (∀ i x, L i (1,x) = l i x ∧ ContDiff ℝ ∞ (l i) ∧
    fderiv ℝ (l i) x (ξ i x) = Complex.I • A i (l i x) ∧
    ∀ y w, (∃! C, Curvature (f i) (A i) (l i) x y w C) ∧
      ∀ C, Curvature (f i) (A i) (l i) x y w C →
        LinearMap.trace ℝ Domain C = 4 * g i x y w) ∧
  ∀ t i x, x ∈ (B i).target → ∃ (j : K) (F : W → W),
    AnalyticAt ℂ F x ∧ F x ∈ (B j).target ∧
    ∀ᶠ z in 𝓝 x, (B j).symm (F z) = E ((E.symm ((B i).symm z)).1, a t (E.symm ((B i).symm z)).2)

def Riemannian (D : K → OpenPartialHomeomorph M Coord) (g : K → P2Q.Field)
    (ν : Measure M) : Prop :=
  GramVolume D g ν ∧
  ∀ (E : OpenPartialHomeomorph M Domain) (G : P2Q.Field),
    (∀ i x, x ∈ E.target → E.symm x ∈ (D i).source →
      let F := rechart D E i
      DifferentiableAt ℝ F x ∧ ∀ u v, G x u v = g i (F x) (fderiv ℝ F x u) (fderiv ℝ F x v)) →
    ∀ B, MeasurableSet B → B ⊆ E.source → ν B = ∫⁻ x in E '' B, density G x

def LinkMetric [ChartedSpace Coord M]
    (D : K → OpenPartialHomeomorph M Coord)
    (g : K → P2Q.Field) (ξ : K → Domain → Domain) (η : K → P2Q.Form)
    (a : C(Reduction.T,C(M,M))) (b : ConeHessian.Space) (ν : Measure M) : Prop :=
  Nonempty M ∧ CompactSpace M ∧ ConnectedSpace M ∧ T2Space M ∧ SecondCountableTopology M ∧
  IsManifold 𝓘(ℝ,Coord) ∞ M ∧ Module.finrank ℝ Coord = 5 ∧
  (∀ p : M, ∃ i, chartAt Coord p = D i) ∧
  ChartMetric D g ∧ ChartContact D g ξ η ∧ ChartTorus D g ξ η a b ∧ Riemannian D g ν ∧
  ∃ (Z : Type) (_ : TopologicalSpace Z) (E : (Ioi (0:ℝ) × M) ≃ₜ Z)
    (B : K → OpenPartialHomeomorph Z W) (f : K → W → ℝ) (A : K → W → W)
    (L : K → ℝ × Domain → W) (l : K → Domain → W),
    ConeCharts D g ξ a E B f A L l ∧
    ∃ (_ : ChartedSpace W Z), IsManifold 𝓘(ℝ,W) ∞ Z ∧
      (∀ p : Z, ∃ i, chartAt W p = B i) ∧
      ∃ δ : Diffeomorph (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Coord)) 𝓘(ℝ,W) (ℝ × M) Z ∞,
        (∀ (r : Ioi (0:ℝ)) p, δ (Real.log r.val,p) = E (r,p)) ∧
        ContDiff ℝ ∞ Real.exp ∧ (∀ r : ℝ, 0 < r → ContDiffAt ℝ ∞ Real.log r)

#check LinkMetric
#print axioms LinkMetric
end Fwd
