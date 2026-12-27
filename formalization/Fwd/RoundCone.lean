import Fwd.RoundCurv
open MeasureTheory Set Metric TopologicalSpace
open PolarVolumes PolarVolumes.Analytic LinkIntegral ConeHessian
open scoped Real ContDiff Manifold Matrix InnerProductSpace
noncomputable section
namespace Fwd.Round
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000
local instance fiveCone : Fact (Module.finrank ℝ E = 5+1) := ⟨rank⟩

def pos : Opens ℝ := ⟨Ioi 0,isOpen_Ioi⟩
def punct : Opens E := ⟨{0}ᶜ,isOpen_compl_singleton⟩

def phi : (↥pos × ↥S) ≃ ↥punct where
  toFun a := ⟨a.1.val • a.2.val,smul_ne_zero (ne_of_gt (show 0 < a.1.val from a.1.property))
    (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp a.2.property).trans_ne one_ne_zero))⟩
  invFun p := ⟨⟨‖p.val‖,norm_pos_iff.mpr p.property⟩,⟨‖p.val‖⁻¹ • p.val,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.property)⟩⟩
  left_inv a := by
    have h : 0 < a.1.val := a.1.property
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [norm_smul,Real.norm_of_nonneg h.le,inv_smul_smul₀ h.ne']
  right_inv p := Subtype.ext (smul_inv_smul₀ (norm_ne_zero_iff.mpr p.property) p.val)

abbrev PC := (𝓘(ℝ,ℝ)).prod (𝓡 5)

def delta : Diffeomorph PC 𝓘(ℝ,E) (↥pos × ↥S) ↥punct ∞ where
  toEquiv := phi
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff punct _).mp
    exact (contMDiff_subtype_val.comp contMDiff_fst).smul (smooth.2.2.2.2.2.2.comp contMDiff_snd)
  contMDiff_invFun := by
    have h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun p : punct => ‖p.val‖) := by
      intro p
      exact contMDiffAt_subtype_iff.mpr ((contDiffAt_id.norm ℝ p.property).contMDiffAt)
    apply ContMDiff.prodMk
    · exact (ContMDiff.subtypeVal_comp_iff pos _).mp h
    · have hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun p : punct => ‖p.val‖⁻¹) := by
        intro p
        exact contMDiffAt_subtype_iff.mpr (((contDiffAt_id.norm ℝ p.property).inv
          (norm_ne_zero_iff.mpr p.property)).contMDiffAt)
      exact (hi.smul contMDiff_subtype_val).codRestrict_sphere (fun x => (phi.symm x).2.property)

def A (t : Reduction.T) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := rotate t
    map_add' := by intro x y; ext i; simp [rotate,mul_add]
    map_smul' := by intro a x; ext i; simp [rotate,mul_left_comm]
  }

theorem analytic (t : Reduction.T) (p : E) : AnalyticAt ℂ (rotate t) p :=
  (A t).analyticAt p

def radial (p : ℝ × ↥S) := p.1 • p.2.val
theorem extend (r : pos) (x : S) : radial (r.val,x) = (delta (r,x)).val := rfl

def getR {r : ℝ} (v : TangentSpace 𝓘(ℝ,ℝ) r) : ℝ := v

theorem dr (p : ℝ × ↥S) (v : TangentSpace PC p) :
    mvfderiv PC radial p v =
    (v.1 : ℝ) • p.2.val + p.1 • embed p.2 v.2 := by
  have a := (smooth.2.2.2.2.2.2 p.2).mdifferentiableAt (by simp)
  have b : MDifferentiableAt PC (𝓡 5) Prod.snd p := mdifferentiableAt_snd
  have c : MDifferentiableAt PC 𝓘(ℝ,ℝ) Prod.fst p := mdifferentiableAt_fst
  change mvfderiv PC (fun z : ℝ × ↥S => z.1 • (Subtype.val ∘ Prod.snd) z) p v = _
  rw [mvfderiv_fun_smul c (a.comp p b),mvfderiv_comp p a b,mfderiv_snd,add_apply,add_comm]
  change (getR (mfderiv PC 𝓘(ℝ,ℝ) Prod.fst p v) • p.2.val) + _ = _
  rw [mfderiv_fst]
  rfl

theorem split (p : ℝ × ↥S) (u v : TangentSpace PC p) :
    ⟪mvfderiv PC radial p u,mvfderiv PC radial p v⟫_ℝ =
      (u.1 : ℝ)*(v.1 : ℝ) + p.1^2 * g p.2 u.2 v.2 := by
  rw [dr,dr]
  exact cone _ _ _ _ _ _

theorem smoothAct (t : Reduction.T) : ContMDiff (𝓡 5) (𝓡 5) ∞ (act t) := by
  let L := (A t).restrictScalars ℝ
  exact (L.contDiff.contMDiff.comp smooth.2.2.2.2.2.2).codRestrict_sphere
    (fun x => (act t x).property)

def push (t : Reduction.T) (x : S) : T x →L[ℝ] T (act t x) :=
  mfderiv (𝓡 5) (𝓡 5) (act t) x

theorem differential (t : Reduction.T) (x : S) (u : T x) :
    embed (act t x) (push t x u) = rotate t (embed x u) := by
  let L := (A t).restrictScalars ℝ
  have d := smooth.2.2.2.2.2.2.mdifferentiable (by simp)
  rw [embed,push,← mvfderiv_comp_apply x (d (act t x)) ((smoothAct t x).mdifferentiableAt (by simp))]
  change mvfderiv (𝓡 5) (L ∘ Subtype.val) x u = _
  rw [mvfderiv_comp_apply x (L.differentiableAt.mdifferentiableAt) (d x),
    mvfderiv_eq_fderiv,L.fderiv]
  rfl

theorem toric (t : Reduction.T) (x : S) :
    (∀ u v, g (act t x) (push t x u) (push t x v) = g x u v) ∧
    push t x (reeb x) = reeb (act t x) ∧
    (∀ u, contact (act t x) (push t x u) = contact x u) ∧
    (∀ r : pos, (delta (r,act t x)).val = rotate t (delta (r,x)).val) := by
  have a (u v : T x) : g (act t x) (push t x u) (push t x v) = g x u v := by
    rw [g,differential,differential,rotate_inner,g]
  have e : push t x (reeb x) = reeb (act t x) := by
    apply faithful
    rw [differential,generator,generator,rotate_I]
    rfl
  refine ⟨a,e,fun u => ?_,fun r => ?_⟩
  · rw [contact,← e,a,contact]
  · exact (map_smul ((A t).restrictScalars ℝ) r.val x.val).symm

#check pos
#print axioms pos
#check punct
#print axioms punct
#check phi
#print axioms phi
#check PC
#print axioms PC
#check delta
#print axioms delta
#check A
#print axioms A
#check analytic
#print axioms analytic
#check radial
#print axioms radial
#check extend
#print axioms extend
#check getR
#print axioms getR
#check dr
#print axioms dr
#check split
#print axioms split
#check smoothAct
#print axioms smoothAct
#check push
#print axioms push
#check differential
#print axioms differential
#check toric
#print axioms toric
end Fwd.Round
