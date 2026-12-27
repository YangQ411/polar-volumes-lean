import Results.CAtlasUpgrade
import Results.NewtonCover
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 480000

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}

/-- The polygon supplies a genuine finite cover with both complete function
spaces. One cover works for every admissible correction and exponent. For each
fixed correction and exponent the continuous metric factor works at every
shift, and the estimate is uniform in the weak input and its data. -/
def PolygonHolder (v : ι → Vec) (F : Fan ι) (z : Plane) : Prop :=
  ∃ (hk : IsCompact (body v z)) (I : Type) (_ : Finite I) (A : Cover I Z4 Plane)
    (H : Genuine v z A),
    (∀ α : ℝ, CompleteSpace (A.ZeroSpace α) ∧ CompleteSpace (A.TwoSpace α)) ∧
    ∀ (h : Plane → ℝ) (k : Plane → Plane),
      (∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y) →
      (∀ y ∈ body v z, ContDiffAt ℝ ∞ k y) →
      (∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y) →
      ∀ (α : ℝ) (ha : 0 < α), α < 1 →
      ∃ (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W),
        (∀ y ∈ interior (body v z), ∀ ξ,
          ‖W y ξ‖^2 = cotNorm (Weight.M v F z (fderiv ℝ k) y) ξ) ∧
        ∀ r : ℝ,
          let j := J hk W hw
          let e := unitTest hk W hw
          ∃ C : ℝ, 0 < C ∧ ∀ (X : space hk W hw) (g : A.ZeroSpace α) (d : ℝ),
            (∀ Y, -energy j X Y + r * ⟪j X,j Y⟫ - d * ⟪j e,j Y⟫ = ⟪H.load hk ha g,j Y⟫) →
            ∃ u : A.TwoSpace α,
              (jetValue u =ᵐ[volume.restrict (body v z)] ⇑(j X)) ∧
              ‖u‖ ≤ C * (‖j X‖ + ‖g‖ + |d|) ∧
              ∀ i, ContDiffOn ℝ 2 (jetValue u ∘ A.proj i) (A.U i)

theorem polygon_holder_upgrade (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) (hA : RealizedCover v z) : PolygonHolder v F z := by
  have hk := Transverse.compact F v hv z hz
  obtain ⟨I,hI,A,hD,hR,hcomplete⟩ := hA
  have H : Genuine v z A := ⟨hD,hR⟩
  refine ⟨hk,I,hI,A,H,hcomplete,?_⟩
  intro h k dh dk hd α ha hl
  exact actual_holder_upgrade height hv h k dh dk hd hk H ha hl

theorem pentagon_holder_upgrade (hz : z ∈ interior PentagonGeometry.fan.body) :
    PolygonHolder PentagonToric.ray PentagonGeometry.fan z :=
  polygon_holder_upgrade PentagonToric.height_one GoodCone.Pentagon.dual_eq hz
    (pentagon_cover hz)

theorem hexagon_holder_upgrade (hz : z ∈ interior HexagonFan.fan.body) :
    PolygonHolder HexagonToric.ray HexagonFan.fan z :=
  polygon_holder_upgrade HexagonToric.height_one GoodCone.Hexagon.dual_eq hz
    (hexagon_cover hz)

#print axioms polygon_holder_upgrade
#print axioms pentagon_holder_upgrade
#print axioms hexagon_holder_upgrade
end PolarVolumes.LocalLift
