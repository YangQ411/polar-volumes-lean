import Results.OpenDescend
import Results.OpenLog
noncomputable section
namespace PolarVolumes.OpenPath
open Lifted Filter
open scoped Topology
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 150000
variable {K Q X : Type} [TopologicalSpace K] [DiscreteTopology K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {w : K → K → ℝ}

/-- Compatibility only requires a common matrix change for base and perturbation.
Individual entries need not descend to the polygon. -/
theorem compatible_log (p : K → Q) (G : Block (X0 w id)) (H : Block (X →L[ℝ] X0 w id))
    {δ : ℝ} (hd : 0 < δ)
    (ha : ∀ x, δ ≤ (atSite G x).a)
    (hg : ∀ x, δ ≤ determinant (atSite G x))
    (hf : ∀ x y, p x = p y → ∃ L R : Matrix (Fin 2) (Fin 2) ℂ,
      matrix (atSite G x) = L * matrix (atSite G y) * R ∧
      ∀ k, matrix (atInc H k x) = L * matrix (atInc H k y) * R) :
    ∃ (f : X → X0 w p) (D : X →L[ℝ] X0 w p), HasStrictFDerivAt f D 0 ∧
      (∀ k x, val (D k) x = mixed (atSite G x) (atInc H k x) / determinant (atSite G x)) ∧
      ∀ᶠ k in 𝓝 (0:X), ∀ x, let A := atSite G x; let V := plus A (atInc H k x); Positive V ∧ 0 < determinant V ∧ val (f k) x = Real.log (determinant V / determinant A) := by
  obtain ⟨T,B,h,hT,hb⟩ := hermitian_log G H hd ha hg
  let g := fun k => logOne (T k + B k k)
  have hn (x) := (hd.trans_le (hg x)).ne'
  have d (k : X) (x y : K) (e : p x = p y) : val (T k) x = val (T k) y := by
    obtain ⟨L,R,h₁,h₂⟩ := hf x y e
    rw [hT,hT]
    exact frame_mixed L R h₁ (h₂ k) (hn y) (hn x)
  have b : ∀ᶠ k in 𝓝 (0:X), ∀ x y, p x = p y → val (g k) x = val (g k) y := by
    filter_upwards [hb] with k hk
    intro x y e
    obtain ⟨L,R,h₁,h₂⟩ := hf x y e
    unfold g
    rw [(hk x).2.2,(hk y).2.2]
    apply congrArg Real.log
    apply frame_ratio L R h₁ _ (hn y) (hn x)
    rw [matrix_add,matrix_add,h₁,h₂,Matrix.mul_add,Matrix.add_mul]
  obtain ⟨f,D,hs,he,hh⟩ := descend_strict p g T h d b
  refine ⟨f,D,hs,fun k x => (he k x).trans (hT k x),?_⟩
  filter_upwards [hh,hb] with k heq hk
  exact fun x => ⟨(hk x).1,(hk x).2.1,(heq x).trans (hk x).2.2⟩

#print axioms compatible_log
end PolarVolumes.OpenPath