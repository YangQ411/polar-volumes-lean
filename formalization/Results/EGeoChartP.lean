import Results.EGeoDescend
import Results.EBanachNormalizeJet
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet


abbrev ChartBlock := Z4 → Matrix Idx Idx ℝ
def chartJ (C : ChartBlock) (p : Z4 × ChartJet) (i j : Idx) :=
    ∑ k, (fderiv ℝ (fun w => C w i k) p.1 (axis j) * p.2.2.1 (axis k) +
      C p.1 i k * p.2.2.2 (axis j) (axis k))

def chartP (C : ChartBlock) (p : Z4 × ChartJet) :=
  (∑ i, chartJ C p i i) + ordered (chartJ C p) (chartJ C p)

theorem chartJ_at (C : ChartBlock) (x : Z4)
    (hc : ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) x)
    (f : Z4 → ℝ) (hf : ContDiffAt ℝ 2 f x) :
    chartJ C (x,chartEntries f x) = jac (fun w => C w *ᵥ realGrad f w) x := by
  funext i j
  have ha (k) := (hc i k).differentiableAt (by simp)
  have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have hg (k : Idx) : DifferentiableAt ℝ (fun y => fderiv ℝ f y (axis k)) x :=
    hd.clm_apply (differentiableAt_const _)
  have ht (k) : DifferentiableAt ℝ (fun y => C y i k * fderiv ℝ f y (axis k)) x :=
    (ha k).mul (hg k)
  unfold jac realGrad Matrix.mulVec dotProduct
  rw [fderiv_fun_sum (fun k _ => ht k),sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_fun_mul (ha k) (hg k),fderiv_clm_apply hd (differentiableAt_const (axis k))]
  simp [chartEntries,mul_comm,add_comm]

theorem chartP_at (C : ChartBlock) (x : Z4)
    (hc : ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) x)
    (f : Z4 → ℝ) (hf : ContDiffAt ℝ 2 f x) :
    let J := jac (fun w => C w *ᵥ realGrad f w) x
    chartP C (x,chartEntries f x) = divergence C f x + ordered J J := by
  intro J
  rw [chartP,chartJ_at C x hc f hf]
  rfl

theorem chartJ_smooth (C : ChartBlock) (p : Z4 × ChartJet)
    (hc : ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) p.1) (i j : Idx) :
    ContDiffAt ℝ ∞ (fun w => chartJ C w i j) p := by
  have hg : ContDiffAt ℝ ∞ (fun w : Z4 × ChartJet => w.2.2.1) p := by fun_prop
  have hh : ContDiffAt ℝ ∞ (fun w : Z4 × ChartJet => w.2.2.2) p := by fun_prop
  unfold chartJ
  apply ContDiffAt.sum
  intro k _
  have h := ((hc i k).fderiv_right (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=axis j))
  exact ((h.comp p contDiffAt_fst).mul (hg.clm_apply (contDiffAt_const (c:=axis k)))).add
    (((hc i k).comp p contDiffAt_fst).mul
      ((hh.clm_apply (contDiffAt_const (c:=axis j))).clm_apply (contDiffAt_const (c:=axis k))))

theorem chartP_smooth (C : ChartBlock) (p : Z4 × ChartJet)
    (hc : ∀ i j, ContDiffAt ℝ ∞ (fun w => C w i j) p.1) :
    ContDiffAt ℝ ∞ (chartP C) p := by
  have h := chartJ_smooth C p hc
  have d (i) : ContDiffAt ℝ ∞ (fun w => diag (chartJ C w) i) p := (h _ _).add (h _ _)
  exact (ContDiffAt.sum (s:=Finset.univ) fun i _ => h i i).add
    (((d 0).mul (d 1)).sub (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (h (0,i) (1,j)).mul (h (1,j) (0,i))))

#print axioms chartP_smooth
#print axioms chartP_at
end FluxJet
end PolarVolumes.LocalLift
