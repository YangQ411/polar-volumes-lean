import Results.EExpoBackground
import Results.EExpoInverse
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

theorem variable_part (a : LiftDomain v z s) (k : Plane → Plane)
    {x : Plane} (hk : ContDiffAt ℝ ∞ k (fromCorner a.T a.q₀ x)) :
    ContDiffAt ℝ ∞ (variablePart a k) x ∧
    dualMatrix (variablePart a k) x = inCorner a.T (dualMatrix k (fromCorner a.T a.q₀ x)) := by
  let M := (linearPart a.T.symm)ᵀ
  let D := (Matrix.toLin' M).toContinuousLinearMap
  have h : ContDiff ℝ ∞ (fromCorner a.T a.q₀) :=
    a.T.symm.toContinuousLinearEquiv.contDiff.add contDiff_const
  refine ⟨D.contDiff.contDiffAt.comp x (hk.comp x h.contDiffAt),?_⟩
  have he := (D.hasFDerivAt.comp x ((hk.differentiableAt (by simp)).hasFDerivAt.comp x
    (fromCorner_diff a.T a.q₀ x))).fderiv
  change fderiv ℝ (variablePart a k) x = _ at he
  rw [dualMatrix,he]
  change LinearMap.toMatrix' ((Matrix.toLin' M).comp
    ((fderiv ℝ k (fromCorner a.T a.q₀ x)).toLinearMap.comp a.T.symm.toLinearMap)) = _
  rw [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',
    inCorner,Matrix.mul_assoc]
  rfl

variable (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {k : Plane → Plane} (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)

include hv dk in
theorem R_spec (a : LiftDomain v z s) {x : Plane} (hx : x ∈ a.D ∩ quadrant) :
    ContDiffAt ℝ ∞ (R a F k) x ∧
    dualMatrix (R a F k) x = remainder v F z a.T a.q₀ a.i a.j k x := by
  obtain ⟨ht,he⟩ := variable_part a k (dk _ (a.patch.mem hx))
  have hb := background_smooth hv a hx
  refine ⟨hb.add ht,?_⟩
  rw [remainder,← he,← background_matrix hv a hx,dualMatrix,show R a F k = (fun x => background a F x + variablePart a k x) by rfl,
    fderiv_fun_add (hb.differentiableAt (by simp)) (ht.differentiableAt (by simp))]
  ext i j
  rfl

variable (hd : ∀ q ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) q)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)
include hv dk hd hU in
theorem genuine (a : LiftDomain v z s) {w : Z} (hw : y w ∈ a.D) :
    Regular (coord (R a F k)) w := by
  obtain ⟨hr,he⟩ := R_spec hv dk a ⟨hw,y_quadrant w⟩
  refine ⟨coord_smooth hr, coord_invertible hr ?_⟩
  rw [he]
  exact a.patch.positive hv dk hd U hU w hw

#print axioms R_spec
#print axioms genuine
end Expo
end PolarVolumes.LocalLift
