import Results.FCompactBound
noncomputable section
namespace PolarVolumes.LocalLift.PathCompact
open Set Filter MeasureTheory Metric Schauder Sobolev Sobolev.Dirichlet
open scoped Topology ContDiff Matrix MatrixOrder 
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 360000

open Schauder.Newton ChartNorm
open scoped Spatial
attribute [local instance high] ChartNorm.chartGroup ChartNorm.chartSpace
  ChartNorm.chartPairGroup ChartNorm.chartPairSpace

/-- A local variant of chart_regular without a smallness or global cover hypothesis. -/
theorem local_bootstrap {x : Z4} {g : Z4 → ℝ} {α M : ℝ} {s : Set Z4}
    (hs : s ∈ 𝓝 x) (hj : Jet s α M g) (hm : 0 ≤ M) (ha : 0 < α) (hl : α < 1)
    (hn : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 g z)
    (P : Z4 × ChartJet → ℝ)
    (hP : ∀ᶠ z in 𝓝 (x,chartEntries g x), ContDiffAt ℝ ∞ P z)
    (hB : ∃ B : Matrix Idx Idx ℝ, B.PosDef ∧
      ∀ H : Lifted.Hess Z4, (∀ a b, H a b = H b a) →
        fderiv ℝ P (x,chartEntries g x) (0,0,0,H) =
          ∑ j, ∑ k, B j k * H (axis j) (axis k))
    (he : ∀ᶠ y in 𝓝 x, P (y,chartEntries g y) = 0) :
    ContDiffAt ℝ ∞ g x := by
  obtain ⟨B,hb,hd⟩ := hB
  obtain ⟨S,hS,hsq,_⟩ := Affine.root _ (hb.submatrix Affine.index.injective)
  let T := shift x (forward S)
  let v := g ∘ T
  have hz : T 0 = x := shift_zero _ _
  have ht : ContDiff ℝ ∞ T := shift_smooth _ _
  have h0 : coord x S (0,entries v 0) = (x,chartEntries g x) := by
    have hh := coord_jet (x:=x) (u:=g) hS 0 (by rw [shift_zero]; exact hn)
    rw [shift_zero] at hh
    exact hh
  have hQ : ∀ᶠ z in 𝓝 (0,entries v 0), ContDiffAt ℝ ∞ (P ∘ coord x S) z := by
    have hw : ∀ᶠ z in 𝓝 (coord x S (0,entries v 0)), ContDiffAt ℝ ∞ P z := by
      rw [h0]; exact hP
    filter_upwards [(coord_smooth x S).continuous.continuousAt.eventually hw] with z hz'
    exact hz'.comp z (coord_smooth x S).contDiffAt
  have hh : Spatial.Normalized (P ∘ coord x S) (entries v 0) := by
    apply normalized hS hsq
    · rw [h0]
      exact hP.self_of_nhds.differentiableAt (by simp)
    · rw [h0]
      exact hd
  have hu : ∀ᶠ y in 𝓝 (0:E), ContDiffAt ℝ 2 v y ∧ (P (coord x S (y,entries v y))) = 0 := by
    have hT : Tendsto T (𝓝 0) (𝓝 x) := by
      have hT := ht.continuous.tendsto 0
      rw [hz] at hT
      exact hT
    filter_upwards [hT.eventually hn.eventually_nhds,hT.eventually he] with y hy hy'
    refine ⟨hy.self_of_nhds.comp y (ht.of_le (by simp)).contDiffAt,?_⟩
    exact (congrArg P (coord_jet (x:=x) (u:=g) hS y hy)).trans hy'
  have hv := Spatial.local_regular hQ hh hu (shifted_bound hs hj hm ha hl (forward S))
  let W := fun z => backward S (z-x)
  have hW : ContDiff ℝ ∞ W := (backward S).contDiff.comp (contDiff_id.sub contDiff_const)
  have hV : ContDiffAt ℝ ∞ v (W x) := by simpa [W] using hv
  have hid : v ∘ W = g := by
    funext z
    simp only [Function.comp_apply,v,W,T,shift,right_inv hS]
    rw [add_comm,sub_add_cancel]
  rw [← hid]
  exact hV.comp x hW.contDiffAt

#print axioms local_bootstrap
end PolarVolumes.LocalLift.PathCompact
