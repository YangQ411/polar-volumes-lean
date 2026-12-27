import Results.FCompactEquation
noncomputable section
namespace PolarVolumes.LocalLift.PathCompact
open Set Filter MeasureTheory Metric Schauder Sobolev Sobolev.Dirichlet
open scoped Topology ContDiff Matrix MatrixOrder 
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 360000


open OpenPath

variable {g φ : Z4 → ℝ} {x : Z4}

/-- Interior smoothness for the lifted elliptic determinant equation. -/
theorem det_regular (hg : ContDiffAt ℝ 2 g x)
    (hj : ∃ W ∈ 𝓝 x, ∃ M : ℝ, 0 ≤ M ∧ Jet W (1/2) M g)
    (hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y)
    (he : ∀ᶠ y in 𝓝 x, determinant (Expo.complexHess g y) = φ y)
    (ha : 0 < (Expo.complexHess g x).a) (hd : 0 < determinant (Expo.complexHess g x)) :
    ContDiffAt ℝ ∞ g x := by
  obtain ⟨s,hs,M,hM,hj⟩ := hj
  refine local_bootstrap hs hj hM (by norm_num) (by norm_num)
    (hg.eventually (by norm_num)) (detPDE φ) ?_ ?_ ?_
  · have ht : Tendsto Prod.fst (𝓝 (x,chartEntries g x)) (𝓝 x) := continuous_fst.continuousAt
    filter_upwards [ht.eventually hp] with p hpp using det_smooth hpp
  · exact ⟨_,cofactor_pos ha hd,det_symbol (p:=(x,chartEntries g x)) hp.self_of_nhds⟩
  filter_upwards [he] with y hy using sub_eq_zero.mpr hy

theorem exp_regular (hg : ContDiffAt ℝ 2 g x)
    (hj : ∃ W ∈ 𝓝 x, ∃ M : ℝ, 0 ≤ M ∧ Jet W (1/2) M g)
    (hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y)
    (he : ∀ᶠ y in 𝓝 x, determinant (Expo.complexHess g y) = Real.exp (φ y))
    (ha : 0 < (Expo.complexHess g x).a) : ContDiffAt ℝ ∞ g x := by
  refine det_regular (φ:=fun y => Real.exp (φ y)) hg hj ?_ he ha ?_
  · filter_upwards [hp] with y hy using hy.exp
  rw [he.self_of_nhds]
  exact Real.exp_pos _

#print axioms exp_regular
end PolarVolumes.LocalLift.PathCompact
