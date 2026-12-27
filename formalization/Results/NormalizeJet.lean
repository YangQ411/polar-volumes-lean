import Results.NormalizeCoeff
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open Set Metric Filter
open scoped Topology ContDiff
set_option synthInstance.maxSize 10000
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 250000

def f0 : FullJet →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
def f1 (j : Fin 4) : FullJet →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (unit j)).comp
    ((ContinuousLinearMap.fst ℝ (Grad E) (Hess E)).comp (ContinuousLinearMap.snd ℝ ℝ _))
def f2 (i j : Fin 4) : FullJet →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (unit j)).comp
    ((ContinuousLinearMap.apply ℝ (Grad E) (unit i)).comp
      ((ContinuousLinearMap.snd ℝ (Grad E) (Hess E)).comp (ContinuousLinearMap.snd ℝ ℝ _)))

variable (b : E → M) (r : ℝ)
def expanded_small {α δ : ℝ} (hb : smooth b 0) (hz : b 0 = 0)
    (hα : 0 < α) (hl : α < 1) (hd : 0 < δ) :=
  family_clm (W:=FullJet) b r f0 f1 f2 hb hz hα hl hd

def expanded_apply (ρ : ℝ) (x : E) (w : FullJet) :=
  compose_apply (W:=FullJet) b r f0 f1 f2 (shrink ρ x) w

#check expanded_small
#print axioms expanded_small
#print axioms expanded_apply
end PolarVolumes.Schauder.Newton.Affine