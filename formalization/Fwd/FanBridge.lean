import Fwd.Cone
import Fwd.FanMeasure

noncomputable section
namespace Fwd
open Sharp RoundTwo.Gen PolarVolumes
open Reduction Diagram
open scoped ContDiff Manifold
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 750000
variable {m : ℕ} {s : Param m ℤ}

def realPatch (hs : Strict (point s)) (i : Index m) : Patch (ray s) :=
  (patch hs i).realPatch (basisData s)

theorem linkCovered (hs : Strict (point s)) : Patch.Covering (sectionT s) :=
  Patch.coverage (σ m) (good hs) (realPatch hs) (fun _ => rfl) (fun _ => rfl) (sectionT s)

@[instance_reducible] def linkChart (hs : Strict (point s)) : ChartedSpace Patch.Coord (Link (ray s)) :=
  Patch.coordSpace (sectionT s) (linkCovered hs)

@[instance_reducible] def coneChart (hs : Strict (point s)) : ChartedSpace Radial.ConeModel (Punctured (ray s)) :=
  letI := linkChart hs
  Radial.charts _

theorem smoothCone (hs : Strict (point s)) :
    letI := linkChart hs
    letI := coneChart hs
    SmoothCone (ray s) := by
  let _ := linkChart hs
  let _ := coneChart hs
  haveI linkManifold : IsManifold 𝓘(ℝ, Radial.LinkModel) ∞ (Link (ray s)) := Patch.coordManifold (sectionT s) (linkCovered hs) (smoothLift s)
  exact smooth_of_atlas _ (heightOne s) (kernelFree hs) linkManifold (Radial.punctured _)

theorem momentBridge (hs : Strict (point s)) : Moment.Bridge (ray s) := by
  have atlas : Moment.ValidAtlas (ray s) :=
    Moment.atlas_of_supports _ (good hs) (realPatch hs) (fun _ => rfl) (fun _ => rfl) (supports hs)
  apply Moment.bridge _ atlas _ _ _ (unitDet s)
  intro y hy
  obtain ⟨F,hne,hF⟩ := Moment.target_point _ hy (Toric.lattice_positive _ _ _ _ (unitDet s))
  obtain ⟨i,x,hx,hrep⟩ := Toric.represent_nonvertex _ _ _ (adjacentDet s) (supports hs)
    (good hs) _ _ _ (unitDet s) F hne
  exact Moment.balanced_rep _ (realPatch hs i) (patch hs i).c_positive
    ((basisData s).off i (σ m i)) x hx F hrep hF

theorem equivariant (hs : Strict (point s)) : Moment.EquivariantBridge (sectionT s) :=
  Moment.equivariant _ (heightOne s) (momentBridge hs)

theorem smoothBridge (hs : Strict (point s)) :
    letI := coneChart hs
    letI := Analytic.Patch.analyticSpace (covered hs)
    ∃ E : Diffeomorph 𝓘(ℝ,Analytic.M) 𝓘(ℝ,Analytic.W) (Punctured (ray s)) (Moment.target (ray s)) ∞,
      ∀ x : coneShell (ray s), (E (Analytic.mk x)).val = Moment.mono (ray s) x.val := by
  let _ := linkChart hs
  let _ := coneChart hs
  let _ := Analytic.Patch.analyticSpace (covered hs)
  obtain ⟨e,he⟩ := momentBridge hs
  exact Analytic.bridge_smooth e he _ (linkCovered hs) (smoothLift s) (covered hs) (basisData s)

open Area Transverse Set Analytic Analytic.Patch Analytic.LinkIntegral Comparison Moment
open scoped Real IntermediateField

theorem sasakiSharp (m : ℕ) :
    ∃ (s : Param m ℤ) (z : Plane) (hs : Strict (Sharp.point s)),
      Sharp.Witness (m+3) (hull (Sharp.point s)) z ∧
      ∃ (S : Solution (interior (body (ray s) z))) (c : ChartConclusion (ray s) z S)
        (hp : ReebSlice.positive (ray s) (direction z)),
        letI := linkChart hs
        letI := coneChart hs
        SasakiEinstein c (covered hs) hp (sectionT s) (σ m) ∧
        Neutral c (covered hs) hp (asFan hs) ∧
        ∃ ν, RiemannianMeasure c (covered hs) hp ν ∧
          (ν univ).toReal / π^3 = 2 * RoundTwo.Minimum.area (hull (Sharp.point s)) z / 27 ∧
          ℚ⟮(ν univ).toReal / π^3⟯ = ℚ⟮RoundTwo.Minimum.area (hull (Sharp.point s)) z⟯ ∧
          IsAlgebraic ℚ ((ν univ).toReal / π^3) ∧
          Module.finrank ℚ ℚ⟮(ν univ).toReal / π^3⟯ = 2*m^2+m+1 := by
  obtain ⟨s,z,hs,hw,S,c,hp,hn,hν⟩ := measuredSharp m
  let _ := linkChart hs
  let _ := coneChart hs
  exact ⟨s,z,hs,hw,S,c,hp,neutral_cone c (covered hs) hp (asFan hs) (sectionT s) hn
    (smoothCone hs) (equivariant hs) (σ m) (labels hs) (smoothBridge hs), hn, hν⟩

#check sasakiSharp
#print axioms sasakiSharp
#check realPatch
#print axioms realPatch
#check linkCovered
#print axioms linkCovered
#check linkChart
#print axioms linkChart
#check coneChart
#print axioms coneChart
#check smoothCone
#print axioms smoothCone
#check momentBridge
#print axioms momentBridge
#check equivariant
#print axioms equivariant
#check smoothBridge
#print axioms smoothBridge
end Fwd

