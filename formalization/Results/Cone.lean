import Results.MomentBridge
import Results.FiniteTopology
import Results.Singular
import Results.AffineDimension
import Results.Diagram
import Results.LinkAction
import Results.RadialSmooth

noncomputable section
namespace PolarVolumes
open scoped Manifold ContDiff
open Reduction Diagram TopologicalSpace
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] (v : ι → Vec)

def SmoothCone [ChartedSpace Patch.Coord (Link v)]
    [ChartedSpace Radial.ConeModel (Punctured v)] : Prop :=
  CompactSpace (Link v) ∧ T2Space (Link v) ∧ SecondCountableTopology (Link v) ∧
  PathConnectedSpace (Link v) ∧ Module.finrank ℝ Patch.Coord = 5 ∧
  IsManifold 𝓘(ℝ,Patch.Coord) ∞ (Link v) ∧
  Nonempty (Punctured v ≃ₜ Radius × Link v) ∧
  T2Space (Punctured v) ∧ SecondCountableTopology (Punctured v) ∧
  Module.finrank ℝ Radial.ConeModel = 6 ∧
  IsManifold 𝓘(ℝ,Radial.ConeModel) ∞ (Punctured v) ∧
  (∀ (x : coneShell v) (a : (β v).ker),
    (∀ i, (AddCircle.toCircle (a.val i) : ℂ) * x.val i = x.val i) → a = 0)

theorem smooth_of_atlas [Nonempty ι] [ChartedSpace Patch.Coord (Link v)]
    [ChartedSpace Radial.ConeModel (Punctured v)] (h : ∀ i, (v i).2.2 = 1)
    (hf : ∀ (x : shell v) (a : (β v).ker), a +ᵥ x = x → a = 0)
    (hl : IsManifold 𝓘(ℝ,Patch.Coord) ∞ (Link v))
    (hc : IsManifold 𝓘(ℝ,Radial.ConeModel) ∞ (Punctured v)) :
    SmoothCone v := by
  let _ := Topology.IsOpenQuotientMap.secondCountableTopology (π_open v)
  refine ⟨link_compact v,link_hausdorff v,inferInstance,link_connected v h,Patch.dim_coord,hl,
    ⟨radialProduct v⟩,(radialProduct v).isEmbedding.t2Space,
    Topology.IsOpenQuotientMap.secondCountableTopology (radialProduct v).symm.isOpenQuotientMap,
    Radial.dim,hc,?_⟩
  intro x a ha
  apply hf (Reduction.normalize v x)
  apply Subtype.ext
  funext i
  change (AddCircle.toCircle (a.val i) : ℂ) * (Reduction.normalize v x).val i = _
  change (AddCircle.toCircle (a.val i) : ℂ) * (((radius v x).val⁻¹ : ℝ) * x.val i) =
    (((radius v x).val⁻¹ : ℝ) * x.val i)
  rw [mul_left_comm,ha]

/-- Algebraic regularity of the actual punctured spectrum, and the
monomial homeomorphism on complex points with the finite generator topology. -/
def AffineRealization (a : PrimeSpectrum (AddMonoidAlgebra ℂ (Toric.lattice v))) : Prop :=
  (AddMonoid.FG (Toric.lattice v) ∧ Algebra.FiniteType ℂ (AddMonoidAlgebra ℂ (Toric.lattice v))) ∧
  (IsDomain (AddMonoidAlgebra ℂ (Toric.lattice v)) ∧
    Algebra.trdeg ℂ (AddMonoidAlgebra ℂ (Toric.lattice v)) = 3 ∧
    ringKrullDim (AddMonoidAlgebra ℂ (Toric.lattice v)) = 3) ∧
  Toric.AffineCone v ∧
  (Toric.puncturedSpectrum (Toric.lattice v))ᶜ = {a} ∧
  (Algebra.smoothLocus ℂ (AddMonoidAlgebra ℂ (Toric.lattice v)))ᶜ = {a} ∧
  Moment.FiniteTopology (Moment.target v) ∧ Moment.Bridge v

namespace PentagonToric

/-- The concrete height-one lattice diagram and its effective smooth reduction. -/
theorem toricCone :
    LatticeCone PentagonGeometry.fan ray nextIndex Reduction.pentagon ∧
    (∀ x : shell ray, Function.Surjective (fderiv ℝ (constraint ray) x.val) ∧
      LocalPresentation ray x.val ∧ Module.finrank ℝ (Tangent ray x.val) = 7) ∧
    SmoothCone ray ∧
    ContMDiff (𝓘(ℝ,Patch.R3).prod 𝓘(ℝ,Patch.Coord)) 𝓘(ℝ,Patch.Coord) ∞
      (Patch.action Reduction.pentagon) ∧
    AffineRealization ray Toric.pentagonApex :=
  ⟨Diagram.P.data,Reduction.Pentagon.regular_coordinates,
    smooth_of_atlas ray height_one pentagon_free Patch.pentagon_link Radial.pentagon_smooth,
    Patch.pentagon_smooth_action, Toric.pentagon_fg,Toric.pentagon_dimension,
    Toric.affineP,Toric.pentagon_apex,Toric.singularP,Moment.finiteTopologyP,Moment.bridgeP⟩

end PentagonToric

namespace HexagonToric

/-- The concrete height-one lattice diagram and its effective smooth reduction. -/
theorem toricCone :
    LatticeCone HexagonFan.fan ray nextIndex Reduction.hexagon ∧
    (∀ x : shell ray, Function.Surjective (fderiv ℝ (constraint ray) x.val) ∧
      LocalPresentation ray x.val ∧ Module.finrank ℝ (Tangent ray x.val) = 8) ∧
    SmoothCone ray ∧
    ContMDiff (𝓘(ℝ,Patch.R3).prod 𝓘(ℝ,Patch.Coord)) 𝓘(ℝ,Patch.Coord) ∞
      (Patch.action Reduction.hexagon) ∧
    AffineRealization ray Toric.hexagonApex :=
  ⟨Diagram.H.data,Reduction.Hexagon.regular_coordinates,
    smooth_of_atlas ray height_one hexagon_free Patch.hexagon_link Radial.hexagon_smooth,
    Patch.hexagon_smooth_action, Toric.hexagon_fg,Toric.hexagon_dimension,
    Toric.affineH,Toric.hexagon_apex,Toric.singularH,Moment.finiteTopologyH,Moment.bridgeH⟩

end HexagonToric

end PolarVolumes
