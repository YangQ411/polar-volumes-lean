import Results.DGeoSpec
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 17000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

namespace RadialJet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Idx → E)

def drift (C : E → Matrix Idx Idx ℝ) (x : E) : Grad E →L[ℝ] ℝ :=
  ∑ i, ∑ j, fderiv ℝ (fun y => C y i j) x (d i) • ContinuousLinearMap.apply ℝ ℝ (d j)

def principal (C : E → Matrix Idx Idx ℝ) (x : E) : Hess E →L[ℝ] ℝ :=
  ∑ i, ∑ j, C x i j •
    (ContinuousLinearMap.apply ℝ ℝ (d j)).comp
      (ContinuousLinearMap.apply ℝ (Grad E) (d i))

variable {C : E → Matrix Idx Idx ℝ} {V : Set E} {x : E}

lemma scale_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : E → ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (y : Y) : ContDiffAt ℝ ∞ (fun x => f x • y) x :=
  hf.smul contDiffAt_const

abbrev Op (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] := Y →L[ℝ] ℝ

@[instance_reducible] def opGroup (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (Op Y) := inferInstance

@[instance_reducible] def opSpace (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (Op Y) := inferInstance

local instance (priority := high) gradGroup : NormedAddCommGroup (Grad E) := opGroup E
local instance (priority := high) gradSpace : NormedSpace ℝ (Grad E) := opSpace E
local instance (priority := high) hessGroup : NormedAddCommGroup (Hess E) := by infer_instance
local instance (priority := high) hessSpace : NormedSpace ℝ (Hess E) := by infer_instance
local instance (priority := high) topGroup : NormedAddCommGroup (Hess E →L[ℝ] ℝ) := opGroup (Hess E)
local instance (priority := high) topSpace : NormedSpace ℝ (Hess E →L[ℝ] ℝ) := opSpace (Hess E)

theorem drift_smooth (hc : ∀ z ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) z) (hx : x ∈ V) :
    ContDiffAt ℝ ∞ (drift d C) x := by
  unfold drift
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  exact scale_smooth (((hc x hx i j).fderiv_right (m:=∞) (by simp)).clm_apply
    (contDiffAt_const (c:=d i))) _

theorem principal_smooth (hc : ∀ z ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) z) (hx : x ∈ V) :
    ContDiffAt ℝ ∞ (principal d C) x := by
  unfold principal
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    scale_smooth (hc x hx i j) _

theorem contraction (hc : ∀ z ∈ V, ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) z) (hx : x ∈ V) {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    drift d C x (fderiv ℝ f x) + principal d C x (fderiv ℝ (fderiv ℝ f) x) =
      ∑ i, fderiv ℝ (fun y => ∑ j, C y i j * fderiv ℝ f y (d j)) x (d i) := by
  have ha (i j) := (hc x hx i j).differentiableAt (by simp)
  have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have hg (j : Idx) : DifferentiableAt ℝ (fun y => fderiv ℝ f y (d j)) x :=
    hd.clm_apply (differentiableAt_const _)
  simp only [drift,principal,sum_apply,← Finset.sum_add_distrib,
    smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,
    ContinuousLinearMap.apply_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht (j) : DifferentiableAt ℝ (fun y => C y i j * fderiv ℝ f y (d j)) x :=
    (ha i j).mul (hg j)
  rw [fderiv_fun_sum (fun j _ => ht j),sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_fun_mul (ha i j) (hg j),fderiv_clm_apply hd (differentiableAt_const (d j))]
  simp [mul_comm,add_comm]

#print axioms contraction
#print axioms drift_smooth
#print axioms principal_smooth
end RadialJet
end PolarVolumes.LocalLift
