import Results.AnalyticChartAction
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace PolarVolumes.Analytic
open Toric Moment Set Filter
open PentagonToric (Vec)
open scoped Classical Manifold ContDiff Topology

def vector (m : Vec) : W := ![(m.1:ℂ),(m.2.1:ℂ),(m.2.2:ℂ)]
def unitCurve (j : Fin 3) (t : ℂ) : W := fun k => if j = k then Complex.exp t else 1

theorem unit_mem (j : Fin 3) (t : ℂ) : unitCurve j t ∈ torus := by
  intro k
  unfold unitCurve
  split
  · exact Complex.exp_ne_zero _
  · exact one_ne_zero

theorem unit_zero (j : Fin 3) : unitCurve j 0 = 1 := by
  funext k
  simp [unitCurve]

theorem unit_χ (j : Fin 3) (t : ℂ) (m : Vec) :
    χ (unitCurve j t) m = Complex.exp (vector m j * t) := by
  fin_cases j <;> simp [χ,unitCurve,vector,Complex.exp_int_mul]

theorem dense_torus : Dense torus := by
  have e : torus = (univ : Set (Fin 3)).pi (fun _ => ({0}ᶜ : Set ℂ)) := by
    ext x
    simp [torus,Set.pi]
  rw [e]
  exact dense_pi _ (fun _ _ => dense_compl_singleton _)

variable {ι : Type} {v : ι → Vec}

theorem det_dual (p q r : Vec) (hd : PentagonToric.det p q r = 1) :
    PentagonToric.det (cross q r) (cross r p) (cross p q) = 1 := by
  have e : PentagonToric.det (cross q r) (cross r p) (cross p q) =
      (PentagonToric.det p q r)^2 := by simp only [PentagonToric.det,cross]; ring
  rw [e,hd,one_pow]

def height (v : ι → Vec) (h : ∀ k, (v k).2.2 = 1) : lattice v :=
  ⟨(0,0,1),by intro k; simp [ev,h]⟩

namespace Patch
variable (P : Patch v)

theorem weight_det :
    PentagonToric.det (P.weights 0) (P.weights 1) (P.weights 2) = 1 :=
  det_dual _ _ _ P.hd

def frame (z : W) (j : Fin 3) : W := fun i => vector (P.weights i) j * z i

theorem frame_derivative (z : W) (j : Fin 3) :
    HasDerivAt (fun t => P.diagonal (unitCurve j t) z) (P.frame z j) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [diagonal,unit_χ]
  simpa [frame] using (((hasDerivAt_id' (0:ℂ)).const_mul
    (vector (P.weights i) j)).cexp.mul_const (z i))

theorem diagonal_one (z : W) : P.diagonal 1 z = z := by
  funext i
  simp [diagonal,χ]

theorem frame_det (z : W) :
    (Matrix.of fun i j => P.frame z j i).det = z 0 * z 1 * z 2 := by
  have h : (PentagonToric.det (P.weights 0) (P.weights 1) (P.weights 2) : ℂ) = 1 := by
    rw [P.weight_det,Int.cast_one]
  calc
    _ = (PentagonToric.det (P.weights 0) (P.weights 1) (P.weights 2) : ℂ) *
        (z 0 * z 1 * z 2) := by
      simp [Matrix.det_fin_three,frame,vector,PentagonToric.det]
      ring
    _ = _ := by rw [h,one_mul]

theorem height_character (z : W) :
    P.monomial z (height v P.hv) = z 0 * z 1 := by
  simp [monomial,coeff,height,f,localizeAt,ev,P.hv,P.hc]

variable [Fintype ι]

theorem in_target (Q : Patch v) {z : W} (hz : z ∈ P.overlap Q) :
    P.transition Q z ∈ cylinder := hz.2

theorem transition_height (Q : Patch v) {z : W} (hz : z ∈ P.overlap Q) :
    P.transition Q z 0 * P.transition Q z 1 = z 0 * z 1 := by
  have e : Q.write (P.transition Q z) = P.write z := Q.write_read (P.write z) hz.2
  have he := congrArg Subtype.val e
  rw [Q.write_val _ (P.in_target Q hz),P.write_val _ hz.1] at he
  rw [← Q.height_character,he,← P.height_character]

theorem transition_frame (Q : Patch v) {z : W} (hz : z ∈ P.overlap Q) (j : Fin 3) :
    fderiv ℂ (P.transition Q) z (P.frame z j) = Q.frame (P.transition Q z) j := by
  have h := (P.analytic_transition Q z hz).differentiableAt.hasFDerivAt
  have d := h.comp_hasDerivAt_of_eq 0 (P.frame_derivative z j)
    (by rw [unit_zero,P.diagonal_one])
  have e : (P.transition Q ∘ fun t => P.diagonal (unitCurve j t) z) =
      fun t => Q.diagonal (unitCurve j t) (P.transition Q z) :=
    funext fun t => P.equivariant Q hz (unit_mem j t)
  rw [e] at d
  exact d.unique (Q.frame_derivative _ _)

theorem det_columns (A : W →L[ℂ] W) (u : Fin 3 → W) :
    (Matrix.of fun i j => A (u j) i).det =
      A.det * (Matrix.of fun i j => u j i).det := by
  have e : (Matrix.of fun i j => A (u j) i) =
      LinearMap.toMatrix' A.toLinearMap * (Matrix.of fun i j => u j i) := by
    ext i j
    exact congrFun (LinearMap.toMatrix'_mulVec A.toLinearMap (u j)).symm i
  rw [e,Matrix.det_mul,LinearMap.det_toMatrix']

theorem transition_dense (Q : Patch v) {z : W} (hz : z ∈ P.overlap Q) (hn : z ∈ torus) :
    (fderiv ℂ (P.transition Q) z).det * z 2 = P.transition Q z 2 := by
  have h := det_columns (fderiv ℂ (P.transition Q) z) (P.frame z)
  simp_rw [P.transition_frame Q hz] at h
  rw [P.frame_det,Q.frame_det,P.transition_height Q hz] at h
  apply mul_left_cancel₀ (mul_ne_zero (hn 0) (hn 1))
  exact (mul_left_comm _ _ _).trans h.symm

theorem transition_jacobian (Q : Patch v) {z : W} (hz : z ∈ P.overlap Q) :
    (fderiv ℂ (P.transition Q) z).det * z 2 = P.transition Q z 2 := by
  have hc : ContDiffAt ℂ ω (P.transition Q) z := (P.analytic_transition Q z hz).contDiffAt
  have hd : ContinuousAt (fun y => (fderiv ℂ (P.transition Q) y).det * y 2) z :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      (hc.continuousAt_fderiv (by simp))).mul (continuous_apply 2).continuousAt
  have hr : ContinuousAt (fun y => P.transition Q y 2) z :=
    (continuous_apply 2).continuousAt.comp hc.continuousAt
  have ho : IsOpen (P.overlap Q) := (P.chart.symm.trans Q.chart).open_source
  let _ : (𝓝[torus] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_torus z)
  have he : (fun y => (fderiv ℂ (P.transition Q) y).det * y 2) =ᶠ[𝓝[torus] z]
      (fun y => P.transition Q y 2) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)]
      with y hn hy
    exact P.transition_dense Q hy hn
  exact tendsto_nhds_unique (hd.continuousWithinAt.congr' he) hr.continuousWithinAt

end Patch
end PolarVolumes.Analytic
