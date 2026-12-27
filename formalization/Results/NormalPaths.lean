import Results.EntropyFrame
import Results.TracePaths

noncomputable section
namespace PolarVolumes.TraceRef
open scoped ContDiff
open Filter Topology Area Gap RealTrace Set Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {N A : Matrix ι I ℝ} {w : ι → ℝ} {C : ℝ}

/-- Interpolation estimates remain uniform under every change of coordinates
whose rows give the same column space. No estimate on a change-of-basis
matrix or its inverse enters the final bound. -/
theorem transfer (hn : Function.Injective N.mulVec) (ha : Function.Injective A.mulVec)
    (hs : Set.range N.mulVec ⊆ Set.range A.mulVec) (hw : ∀ i, 0 < w i)
    (hr : ∀ i j, |Residual.R N w i j| ≤ C) (i j : ι) :
    |Residual.R A w i j| ≤ C := by
  have one (b : ι) : ∃ y, Residual.energy A w (Pi.single b 1) y ≤ C := by
    let v : ι → ℝ := Pi.single b 1
    let x := Residual.fit N w *ᵥ v
    obtain ⟨y,ey⟩ := hs (show N *ᵥ x ∈ Set.range N.mulVec from ⟨x,rfl⟩)
    refine ⟨y,?_⟩
    have eq : Residual.energy A w v y = Residual.energy N w v x := by
      unfold Residual.energy
      rw [ey]
    change Residual.energy A w v y ≤ C
    rw [eq]
    have h := (Residual.minimum N w hn hw v).1
    rw [show Residual.energy N w v x = _ from h]
    unfold v
    rw [Matrix.mulVec_single_one,single_one_dotProduct]
    exact (abs_le.mp (hr b b)).2
  obtain ⟨u,hu⟩ := one i
  obtain ⟨v,hv⟩ := one j
  exact (Residual.entry_bound A w ha hw i j u v).trans (by linarith)

/-- Both paths, in any simultaneous normal frame. The arbitrary constant c
accounts for the scalar normalization and the constant determinant change. -/
theorem normal_paths {f g : Plane → ℝ} {a : ι → ℝ} (eg : Entropy A a g)
    (hn : Function.Injective N.mulVec) (ha : Function.Injective A.mulVec)
    (hs : Set.range N.mulVec ⊆ Set.range A.mulVec) {x : Plane}
    (hc : 0 ≤ C) (hr : ∀ i j, |Residual.R N (ell A a g x) i j| ≤ C)
    (hf : ContDiff ℝ ∞ f) (hpf : Positive f) (hpg : Positive g) (h : Normal f x 1 1)
    {p q : ℝ} (d : Normal g x p q) (hp : 0 < p) (hq : 0 < q)
    {σ t c : ℝ} (hσ : σ ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (he : ∀ y, Real.log (determinant f y) =
      (1-σ)*Real.log (determinant g y) - 3*σ*(t*f y + (1-t)*g y)+c) :
    -(6*C)*lap f g x ≤ lap f (fun y => Real.log (lap f g y)) x := by
  have hb : AbsRefBound g x p q (2*C) :=
    eg.curvature x d hp hq hc (transfer hn ha hs (eg.positive x) hr)
  rw [show 6*C = 3*(2*C) by ring]
  exact path_trace_bound hf hpf eg.smooth hpg h d hp hq (by positivity) hb hσ ht he

#print axioms normal_paths
end PolarVolumes.TraceRef
