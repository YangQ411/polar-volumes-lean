import Results.EBanachNormalizeJet
import Results.ESpatialTransport
noncomputable section
namespace PolarVolumes.LocalLift
open Area Set Filter Lifted Schauder Schauder.Newton
open scoped Topology ContDiff Matrix MatrixOrder Spatial
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
namespace ChartNorm

section
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev J2 (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ℝ × Lifted.Grad V × Lifted.Hess V

def pull (L : X →L[ℝ] V) : J2 V →L[ℝ] J2 X :=
  let C := (ContinuousLinearMap.compL ℝ X V ℝ).flip L
  { toFun := fun j => (j.1,j.2.1.comp L,C.comp (j.2.2.comp L))
    map_add' := by intro u v;ext <;> rfl
    map_smul' := by intro c u;ext <;> rfl
    cont := by
      have hg : Continuous (fun j : J2 V => j.2.1) := continuous_snd.fst
      have hh : Continuous (fun j : J2 V => j.2.2) := continuous_snd.snd
      exact continuous_fst.prodMk ((hg.clm_comp continuous_const).prodMk
        ((continuous_const (y:=C)).clm_comp (hh.clm_comp continuous_const))) }

def jet (u : V → ℝ) (x : V) : J2 V :=
  (u x, fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x)

def shift (x : V) (L : X →L[ℝ] V) (y : X) : V := x + L y
theorem shift_smooth (x : V) (L : X →L[ℝ] V) : ContDiff ℝ ∞ (shift x L) :=
  contDiff_const.add L.contDiff
theorem shift_zero (x : V) (L : X →L[ℝ] V) : shift x L 0 = x := by simp [shift]

theorem jet_shift (x : V) (L : X →L[ℝ] V) {u : V → ℝ} (y : X)
    (hu : ∀ᶠ z in 𝓝 (shift x L y), ContDiffAt ℝ 2 u z) :
    jet (u ∘ shift x L) y = pull L (jet u (shift x L y)) := by
  have hL (z : X) : HasFDerivAt (shift x L) L z := L.hasFDerivAt.const_add x
  let C := (ContinuousLinearMap.compL ℝ X V ℝ).flip L
  have h : fderiv ℝ (u ∘ shift x L) =ᶠ[𝓝 y] C ∘ (fderiv ℝ u ∘ shift x L) := by
    filter_upwards [(hL y).continuousAt.eventually hu] with z hz
    exact (((hz.differentiableAt (by norm_num)).hasFDerivAt).comp z (hL z)).fderiv
  have h₂ := (hu.self_of_nhds.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have hh := (C.hasFDerivAt.comp y (h₂.hasFDerivAt.comp y (hL y))).fderiv
  rw [jet,h.fderiv_eq,h.eq_of_nhds,hh]
  rfl

end

def symmH : Lifted.Hess E →L[ℝ] Lifted.Hess E :=
  ({ toFun := fun H => (1/2:ℝ) • (H + H.flip)
     map_add' := by intro u v;ext;simp;ring
     map_smul' := by intro c u;ext;simp;ring } : Lifted.Hess E →ₗ[ℝ] Lifted.Hess E).toContinuousLinearMap

lemma symmH_eval (H : Lifted.Hess E) (x y : E) :
    symmH H x y = 1/2 * (H x y + H y x) := rfl

def symmJet : FullJet →L[ℝ] FullJet :=
  ({ toFun := fun j => (j.1,j.2.1,symmH j.2.2)
     map_add' := by intro u v;ext <;> simp
     map_smul' := by intro c u;ext <;> simp } : FullJet →ₗ[ℝ] FullJet).toContinuousLinearMap

lemma symmJet_actual {u : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 u x) :
    symmJet (entries u x) = entries u x := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change symmH (fderiv ℝ (fderiv ℝ u) x) = _
  ext a b
  rw [symmH_eval,(h.isSymmSndFDerivAt (by norm_num)).eq a b]
  simp only [entries]
  rw [(h.isSymmSndFDerivAt (by norm_num)).eq a b]
  ring

#print axioms symmJet_actual
#print axioms jet_shift
end ChartNorm
end PolarVolumes.LocalLift
