import Results.EExpoScale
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

def variablePart (a : LiftDomain v z s) (k : Plane → Plane)
    (x : Plane) : Plane := (linearPart a.T.symm)ᵀ *ᵥ k (fromCorner a.T a.q₀ x)

def background (a : LiftDomain v z s) (F : Fan ι) (x : Plane) : Plane := fun i =>
  ∑ l ∈ rest a.i a.j, chartRows F z a.T l i *
    (1 + Real.log (Residual.labels v z (fromCorner a.T a.q₀ x) l))

def R (a : LiftDomain v z s) (F : Fan ι) (k : Plane → Plane) (x : Plane) :=
  background a F x + variablePart a k x

theorem change_label (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (a : LiftDomain v z s) (x : Plane) (l : ι) :
    Residual.labels v z (fromCorner a.T a.q₀ x) l =
      Residual.labels v z a.q₀ l + dot ((chartRows F z a.T).row l) x := by
  change _ = _ + (chartRows F z a.T l 0 * x 0 + chartRows F z a.T l 1 * x 1)
  rw [chartRows_spec v F z hv a.T a.q₀,chartRows_spec v F z hv a.T a.q₀]
  have he : a.T.symm x = x 0 • a.T.symm (Pi.single 0 1) +
      x 1 • a.T.symm (Pi.single 1 1) := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  simp only [Residual.labels,hv,fromCorner,lift,he,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem background_smooth (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (a : LiftDomain v z s) {x : Plane} (hx : x ∈ a.D ∩ quadrant) :
    ContDiffAt ℝ ∞ (background a F) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro l hl
  have he : ContDiffAt ℝ ∞ (fun p => Residual.labels v z (fromCorner a.T a.q₀ p) l) x := by
    simp_rw [change_label hv]
    exact contDiffAt_const.add (cot ((chartRows F z a.T).row l)).contDiff.contDiffAt
  exact contDiffAt_const.mul (contDiffAt_const.add (he.log (a.patch.restPos _ hx l hl).ne'))

theorem background_matrix (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (a : LiftDomain v z s) {x : Plane} (hx : x ∈ a.D ∩ quadrant) :
    dualMatrix (background a F) x = referencePart v F z a.T a.q₀ a.i a.j x := by
  let m (i : Fin 2) (l : ι) (t : Plane) := chartRows F z a.T l i *
    (1 + Real.log (Residual.labels v z (fromCorner a.T a.q₀ t) l))
  have d (i : Fin 2) (l : ι) (hl : l ∈ rest a.i a.j) :
      HasFDerivAt (m i l)
       ((chartRows F z a.T l i * (Residual.labels v z (fromCorner a.T a.q₀ x) l)⁻¹) •
         cot ((chartRows F z a.T).row l)) x := by
    have h : HasFDerivAt (fun p => Residual.labels v z (fromCorner a.T a.q₀ p) l)
        (cot ((chartRows F z a.T).row l)) x := by
      simp_rw [change_label hv]
      exact (cot ((chartRows F z a.T).row l)).hasFDerivAt.const_add (Residual.labels v z a.q₀ l)
    rw [mul_smul]
    exact ((h.log (a.patch.restPos _ hx l hl).ne').const_add 1).const_mul _
  ext i j
  let P := (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ)
  have h := (P.hasFDerivAt.comp x
    ((background_smooth hv a hx).differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (fun t => ∑ l ∈ rest a.i a.j, m i l t) x = _ at h
  rw [fderiv_fun_sum (fun l hl => (d i l hl).differentiableAt)] at h
  rw [dualMatrix,LinearMap.toMatrix'_apply,referencePart,Matrix.of_apply]
  change (P.comp (fderiv ℝ (background a F) x)) (Pi.single j 1) = _
  rw [← h,sum_apply]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [(d i l hl).fderiv]
  fin_cases j <;> simp [cot_apply,dot,Matrix.row]

#print axioms background_matrix
end Expo
end PolarVolumes.LocalLift
