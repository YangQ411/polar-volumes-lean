import Results.ESpatialInstances
import Results.NormalizeJet
import Results.ESpatialCompact
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000
open Schauder Schauder.Newton

/-- The scale and translation, cutoff jet, base point and background jet. -/
abbrev Params := ((ℝ × E) × FullJet) × (E × FullJet)
abbrev Input := Params × FullJet
def traceCLM : FullJet →L[ℝ] ℝ := ∑ i : Fin 4, Affine.f2 i i
theorem trace_entries {w : E → ℝ} (hw : ContDiff ℝ 2 w) (x : E) :
    traceCLM (entries w x) = lap w x := by
  rw [traceCLM,sum_apply,lap]
  simp only [dir2 hw]
  rfl

def S (r : ℝ) (z : FullJet) : FullJet := (r^2*z.1,r • z.2.1,z.2.2)
def phys (a : Input) := a.1.2.2 + S a.1.1.1.1 a.2
def moved (a : Input) := a.1.2.1 + (a.1.1.1.1^2 * a.1.1.2.1) • a.1.1.1.2
def frame (a : Input) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + a.1.1.1.1 • a.1.1.2.2.1.smulRight a.1.1.1.2
def bend (T : E →L[ℝ] E) (H : Hess E) : Hess E :=
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip T).comp (H.comp T)
def correction (a : Input) : FullJet :=
  let p := (phys a).2.1 a.1.1.1.2
  let H := (phys a).2.2
  (0,p • a.1.1.2.2.1,p • a.1.1.2.2.2 + (bend (frame a) H - H))
def forcing (P : E × FullJet → ℝ) (a : Input) :=
  traceCLM (a.2 + correction a) - P (moved a,phys a) + P a.1.2

theorem smooth_phys : ContDiff ℝ ∞ phys := by
  unfold phys S
  fun_prop

theorem smooth_frame : ContDiff ℝ ∞ frame := by
  unfold frame
  have h : ContDiff ℝ ∞ (fun a : Input => a.1.1.2.2.1) := by fun_prop
  have g : ContDiff ℝ ∞ (fun a : Input => a.1.1.1.2) := by fun_prop
  have t : ContDiff ℝ ∞ (fun a : Input => a.1.1.1.1) := by fun_prop
  exact contDiff_const.add (t.smul (h.smulRight g))

theorem smooth_correction : ContDiff ℝ ∞ correction := by
  have hp : ContDiff ℝ ∞ (fun a : Input => (phys a).2.1 a.1.1.1.2) :=
    smooth_phys.snd.fst.clm_apply (by fun_prop)
  have hH := smooth_phys.snd.snd
  let T : (E →L[ℝ] E) →L[ℝ] Grad E →L[ℝ] Grad E := (ContinuousLinearMap.compL ℝ E E ℝ).flip
  have hb : ContDiff ℝ ∞ (fun a : Input => bend (frame a) (phys a).2.2) :=
    (T.contDiff.comp smooth_frame).clm_comp
      (hH.clm_comp smooth_frame)
  exact contDiff_const.prodMk ((hp.smul (by fun_prop)).prodMk
    ((hp.smul (by fun_prop)).add (hb.sub hH)))

theorem smooth_forcing {P : E × FullJet → ℝ} (hp : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (forcing P) := by
  have hm : ContDiff ℝ ∞ moved := by unfold moved; fun_prop
  exact ((traceCLM.contDiff.comp (contDiff_snd.add smooth_correction)).sub
    (hp.comp (hm.prodMk smooth_phys))).add (hp.comp (show ContDiff ℝ ∞ (fun a : Input => a.1.2) by fun_prop))

def frozen (η U : FullJet) : Params := (((0,0),η),(0,U))
theorem zero_correction (η U z : FullJet) : correction (frozen η U,z) = 0 := by
  ext <;> simp [correction,bend,frame,frozen]
theorem frozen_forcing (P : E × FullJet → ℝ) (η U z : FullJet) :
    forcing P (frozen η U,z) = traceCLM z - P (0,U + (0,0,z.2.2)) + P (0,U) := by
  rw [forcing,zero_correction,add_zero]
  simp [moved,phys,frozen,S]

def Normalized (P : E × FullJet → ℝ) (U : FullJet) : Prop :=
  HasFDerivAt (fun z : FullJet => P (0,U + (0,0,z.2.2))) traceCLM 0

theorem linearized {P : E × FullJet → ℝ} {U : FullJet} (hn : Normalized P U) (η : FullJet) :
    HasFDerivAt (fun z => forcing P (frozen η U,z)) (0 : FullJet →L[ℝ] ℝ) 0 := by
  simp only [frozen_forcing]
  unfold Normalized at hn
  simpa only [sub_self] using! (traceCLM.hasFDerivAt.sub hn).add_const (P (0,U))
#print axioms linearized
end PolarVolumes.Spatial
