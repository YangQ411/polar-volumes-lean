import QChart
import QLevel
import Mathlib.Topology.Homotopy.Equiv

noncomputable section
namespace P2Q
open PolarVolumes PolarVolumes.Analytic PolarVolumes.Plus.Quadratic
open LinkIntegral Set
open scoped ContDiff Real Classical Manifold
set_option maxHeartbeats 160000
set_option synthInstance.maxSize 32000
set_option synthInstance.maxHeartbeats 800000

-- X from QChart is definitionally the same type as Y from QLevel.
def proj : C(X,L) := ⟨Section.project dataQ, Section.project_cont dataQ⟩
def incl : C(L,X) := ⟨Subtype.val, continuous_subtype_val⟩

theorem retract : proj.comp incl = ContinuousMap.id L :=
  ContinuousMap.ext (Section.project_level dataQ)

theorem contAlong {Z : Type} [TopologicalSpace Z] (r : ℝ × Z → Z)
    (f : Z → ℝ) (hr : Continuous r) (hf : Continuous f) :
    Continuous (fun p : unitInterval × Z => r ((p.1.val - 1) * f p.2,p.2)) := by
  fun_prop

def radialH : (incl.comp proj).Homotopy (ContinuousMap.id X) where
  toFun p := Patch.radial chosenCenter ((p.1.val - 1) * Section.time (Section.potential chartData) p.2) p.2
  continuous_toFun := contAlong (fun z : ℝ × X => Patch.radial chosenCenter z.1 z.2)
    (Section.time (Section.potential chartData))
    (Section.radial_cont ray chosenCenter) (Section.time_cont dataQ)
  map_zero_left x := by
    change Patch.radial chosenCenter ((0 - 1) * Section.time (Section.potential chartData) x) x =
      Patch.radial chosenCenter (-Section.time (Section.potential chartData) x) x
    rw [zero_sub,neg_one_mul]
  map_one_left x := by
    change Patch.radial chosenCenter ((1 - 1) * Section.time (Section.potential chartData) x) x = x
    rw [sub_self,zero_mul,Section.radial_zero]

theorem radialFixed (t : unitInterval) (l : L) : radialH (t,incl l) = incl l := by
  change Patch.radial chosenCenter ((t.val - 1) * Section.time (Section.potential chartData) l.val)
    l.val = l.val
  rw [Section.time_level,mul_zero,Section.radial_zero]

def radialEquiv : ContinuousMap.HomotopyEquiv X L where
  toFun := proj
  invFun := incl
  left_inv := ⟨radialH⟩
  right_inv := by rw [retract]

def radiusChart : (Ioi (0:ℝ) × L) ≃ₜ X := positiveProduct dataQ

theorem radiusQ (x : X) :
    ((radiusChart.symm x).1.val)^2 = 2 * chartData.choose x ∧
    (radiusChart.symm x).2 = proj x :=
  ⟨positive_radius dataQ x,rfl⟩

theorem coneQ (i : K) (r : Ioi (0:ℝ)) (x u v : Domain) (s t : ℝ) :
    let F := radiusLift chartData covered positive i.1 i.2 modelEquiv
    i.1.write (F (r.val,x)) = radiusChart (r,(DQ i).symm (modelEquiv.symm x)) ∧
    Levi.normalizedMetric (chartData.choose ∘ i.1.write) (F (r.val,x))
      (fderiv ℝ F (r.val,x) (s,u)) (fderiv ℝ F (r.val,x) (t,v)) =
      s*t + r.val^2 * gQ i x u v :=
  ⟨radius_identity chartData covered positive i.1 i.2 modelEquiv r x,
   radius_splitting chartData covered positive i.1 i.2 modelEquiv r.val r.property x u v s t⟩

theorem ricciQ (i : K) (x y w : Domain) :
    (∃! B, RealizesCurvature chartData covered positive i.1 i.2 modelEquiv x y w B) ∧
    ∀ B, RealizesCurvature chartData covered positive i.1 i.2 modelEquiv x y w B →
      LinearMap.trace ℝ Domain B = 4 * gQ i x y w :=
  coordinate_einstein chartData covered positive i.1 i.2 modelEquiv x y w

#check proj
#print axioms proj
#check incl
#print axioms incl
#check retract
#print axioms retract
#check contAlong
#print axioms contAlong
#check radialH
#print axioms radialH
#check radialFixed
#print axioms radialFixed
#check radialEquiv
#print axioms radialEquiv
#check radiusChart
#print axioms radiusChart
#check radiusQ
#print axioms radiusQ
#check coneQ
#print axioms coneQ
#check ricciQ
#print axioms ricciQ
end P2Q
