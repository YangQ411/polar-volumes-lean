import Results.EBanachNormalizeMatrix
import Results.EBanachNormalizePull

noncomputable section
namespace PolarVolumes.LocalLift
open Area Set Filter Lifted Schauder Schauder.Newton Sobolev
open scoped Topology ContDiff Matrix MatrixOrder Spatial
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 210000
namespace ChartNorm
open Affine

local instance (priority := high) chartGroup : NormedAddCommGroup ChartJet := by infer_instance
local instance (priority := high) chartSpace : NormedSpace ℝ ChartJet := by infer_instance
local instance (priority := high) chartPairGroup : NormedAddCommGroup (Z4 × ChartJet) := by infer_instance
local instance (priority := high) chartPairSpace : NormedSpace ℝ (Z4 × ChartJet) := by infer_instance

variable {S : M} {x : Z4} {P : Z4 × ChartJet → ℝ} {u : Z4 → ℝ}

private theorem comp_derivative {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X → ℝ} (a : X) (b : FullJet → X) (L : FullJet →L[ℝ] X)
    (h : ∀ z, b z = a + L z) (hd : DifferentiableAt ℝ P a)
    (hl : ∀ z, fderiv ℝ P a (L z) = Spatial.traceCLM z) :
    HasFDerivAt (P ∘ b) Spatial.traceCLM 0 := by
  have hb : HasFDerivAt b L 0 := by
    rw [funext h]
    exact L.hasFDerivAt.const_add _
  have h0 : b 0 = a := by rw [h,map_zero,add_zero]
  have hx : HasFDerivAt P (fderiv ℝ P a) (b 0) := by rw [h0]; exact hd.hasFDerivAt
  exact (hx.comp 0 hb).congr_fderiv (ContinuousLinearMap.ext hl)

private theorem smooth_op {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L : X →L[ℝ] V) : ContDiff ℝ ∞ L :=
  L.contDiff

def coord (x : Z4) (S : M) (z : E × FullJet) : Z4 × ChartJet :=
  (shift x (forward S) z.1, pull (backward S) (symmJet z.2))

theorem coord_smooth (x : Z4) (S : M) : ContDiff ℝ ∞ (coord x S) :=
  ((shift_smooth x (forward S)).comp contDiff_fst).prodMk
    ((smooth_op (X:=FullJet) (V:=ChartJet) (pull (backward S))).comp (symmJet.contDiff.comp contDiff_snd))

theorem coord_jet (hs : S.PosDef) (y : E)
    (hu : ∀ᶠ z in 𝓝 (shift x (forward S) y), ContDiffAt ℝ 2 u z) :
    coord x S (y,entries (u ∘ shift x (forward S)) y) =
      (shift x (forward S) y,chartEntries u (shift x (forward S) y)) := by
  have h : ContDiffAt ℝ 2 (u ∘ shift x (forward S)) y :=
    hu.self_of_nhds.comp y ((shift_smooth x (forward S)).of_le (by simp)).contDiffAt
  simp only [coord,symmJet_actual h]
  change (shift x (forward S) y,pull (backward S) (jet (u ∘ shift x (forward S)) y)) = _
  rw [jet_shift x (forward S) y hu]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · apply ContinuousLinearMap.ext
    intro a
    change fderiv ℝ u _ (forward S (backward S a)) = _
    rw [right_inv hs]
    rfl
  · apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    change fderiv ℝ (fderiv ℝ u) _ (forward S (backward S a)) (forward S (backward S b)) = _
    rw [right_inv hs,right_inv hs]
    rfl

def increment (S : M) : FullJet →L[ℝ] Z4 × ChartJet :=
  let h := (ContinuousLinearMap.snd ℝ (Lifted.Grad E) (Lifted.Hess E)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Lifted.Grad E × Lifted.Hess E))
  let j : FullJet →L[ℝ] FullJet :=
    (0 : FullJet →L[ℝ] ℝ).prod ((0 : FullJet →L[ℝ] Lifted.Grad E).prod h)
  (0 : FullJet →L[ℝ] Z4).prod ((pull (backward S)).comp (symmJet.comp j))

theorem normalized {B : Matrix Idx Idx ℝ} {U : FullJet}
    (hs : S.PosDef) (hsq : S * S = B.submatrix index index)
    (hd : DifferentiableAt ℝ P (coord x S (0,U)))
    (hb : ∀ H : Lifted.Hess Z4, (∀ a b, H a b = H b a) →
      fderiv ℝ P (coord x S (0,U)) (0,0,0,H) = ∑ i, ∑ j, B i j * H (axis i) (axis j)) :
    Spatial.Normalized (P ∘ coord x S) U := by
  refine comp_derivative (X:=Z4 × ChartJet) (P:=P) (coord x S (0,U))
    (fun j => coord x S (0,U + (0,0,j.2.2))) (increment S) ?_ hd ?_
  · intro j
    change (shift x (forward S) 0,pull (backward S) (symmJet (U + (0,0,j.2.2)))) =
        (shift x (forward S) 0,pull (backward S) (symmJet U)) + (0,pull (backward S) (symmJet (0,0,j.2.2)))
    simp [map_add]
  intro j
  let H := (increment S j).2.2.2
  have he (a b) : H a b = 1/2 * (j.2.2 (backward S a) (backward S b) +
      j.2.2 (backward S b) (backward S a)) := rfl
  have hsym : ∀ a b, H a b = H b a := by intro a b;rw [he,he,add_comm]
  change fderiv ℝ P (coord x S (0,U)) (0,0,0,H) = _
  rw [hb H hsym,contract hs hsq H,Spatial.traceCLM,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,left_inv hs]
  change _ = j.2.2 (unit i) (unit i)
  ring

#print axioms normalized
#print axioms coord_jet
end ChartNorm
end PolarVolumes.LocalLift
