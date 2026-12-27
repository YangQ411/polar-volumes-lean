import Results.FCalabiWir
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000
variable {U : Patch}


def rlift (u : Z4 → ℝ) (hu : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ u x) : Fn U :=
  lift (Complex.ofRealCLM ∘ u) (fun x hx => Complex.ofRealCLM.contDiff.contDiffAt.comp x (hu x hx))

@[simp] theorem ev_rlift (x : U.dom) (u : Z4 → ℝ) (hu : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ u x) :
    ev x (rlift u hu) = (u x : ℂ) := rfl

@[simp] theorem star_rlift (u : Z4 → ℝ) (hu : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ u x) :
    star (rlift u hu) = rlift u hu := by
  apply fn_ext
  intro x
  simp

theorem ev_part_rlift (x : U.dom) (v : Z4) (u : Z4 → ℝ)
    (hu : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ u x) :
    ev x (part v (rlift u hu)) = (fderiv ℝ u x v : ℂ) := by
  have he : fn (rlift u hu) =ᶠ[𝓝 (x:Z4)] (Complex.ofRealCLM ∘ u) :=
    extend_congr x.property _ _ (fun _ => rfl)
  have df := ((hu x x.property).differentiableAt (by simp)).hasFDerivAt
  have dg := (Complex.ofRealCLM.hasFDerivAt (x := u x)).comp (x:Z4) df
  rw [ev_part,he.fderiv_eq,dg.fderiv]
  rfl

theorem ev_second_rlift (x : U.dom) (v w : Z4) (u : Z4 → ℝ)
    (hu : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ u x) :
    ev x (part v (part w (rlift u hu))) = (fderiv ℝ (fderiv ℝ u) x v w : ℂ) := by
  let d (z : Z4) := fderiv ℝ u z w
  have hd : ∀ y ∈ U.dom, ContDiffAt ℝ ∞ d y :=
    fun y hy => ((hu y hy).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
  have h : part w (rlift u hu) = rlift d hd := fn_ext fun y => ev_part_rlift y w u hu
  have hf := ((hu x x.property).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have e : fderiv ℝ d x v = fderiv ℝ (fderiv ℝ u) x v w := by
    have hr := (hf.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜:=ℝ) w (x:Z4))).fderiv
    exact (DFunLike.congr_fun hr v).trans (by simp)
  rw [h,ev_part_rlift,e]

theorem part_exp_lift (v : Z4) (u : Z4 → ℝ)
    (hu : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ u x) :
    let E := rlift (fun x => Real.exp (u x)) (U:=U) (fun x hx => (hu x hx).exp)
    part v E = E * part v (rlift u hu) := by
  intro E
  apply fn_ext
  intro x
  have he := ((hu x x.property).differentiableAt (by simp)).hasFDerivAt.exp
  unfold E
  rw [ev_part_rlift,he.fderiv,map_mul,ev_part_rlift,ev_rlift]
  simp

theorem D_exp_lift (i : Ix) (u : Z4 → ℝ)
    (hu : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ u x) :
    let E := rlift (fun x => Real.exp (u x)) (U:=U) (fun x hx => (hu x hx).exp)
    D i E = E * D i (rlift u hu) := by
  intro E
  rw [D,wir_apply,wir_apply,part_exp_lift _ u hu,part_exp_lift _ u hu]
  ring
#print axioms D_exp_lift
end PolarVolumes.LocalLift.Calabi
