import Results.BoundaryDet
import Results.SobolevGraph

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Input Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {i j : ι} {D : Set Plane}

variable (P : Patch v z T q₀ i j D)
    {k : Plane → Plane} (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)

variable (hd : ∀ q ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) q)
    (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)

include hv P dk hU in
theorem Patch.congruence (q : Plane) (hq : q ∈ interior (body v z)) :
    dualMatrix U.g q = (linearPart T)ᵀ *
      ((diagonal (corner T q₀ q))⁻¹ + remainder v F z T q₀ i j k (corner T q₀ q)) *
        linearPart T := by
  have e : fromCorner T q₀ (corner T q₀ q) = q := by simp [fromCorner,corner]
  have h := corrected_split v F z hv T q₀ i j P.distinct P.matchLabels k dk
    (corner T q₀ q) (by rw [e]; exact hq)
  rw [e, ← hU] at h
  rw [← h]
  exact undoCorner _ _

include hv P dk hd hU in
theorem Patch.positive (w : Polar) (hw : y w ∈ D) :
    let S := remainder v F z T q₀ i j k
    (block (L w) (S (y w))).PosDef := by
  intro S
  refine (axes_positive P.domain (P.cont dk F) ?_ w hw ?_).1
  · intro t ht ha
    have hq := P.inside hv ht ha
    have e := corrected_split v F z hv T q₀ i j P.distinct P.matchLabels k dk t hq
    rw [← hU] at e
    rw [← e]
    exact coordPos T (dual_pos U _ hq) (undoCorner _ _)
  · rw [← block_det _ _ (L_mul_transpose _)]
    have hp := hd _ (P.mem ⟨hw,y_quadrant _⟩)
    change 0 < Weight.disc v F z (fderiv ℝ k) (liftPoint T q₀ w) at hp
    rw [P.disc_axes hv dk hd w hw] at hp
    exact right_ne_zero_of_mul hp.ne'

include hv P dk hd hU in
theorem Patch.geometry {s : Set Plane}
    (hc : IsCompact (closure (Sobolev.domain T q₀ s)))
    (hm : MapsTo y (closure (Sobolev.domain T q₀ s)) D) :
    let S := remainder v F z T q₀ i j k
    (∀ q ∈ s ∩ sector T q₀, q ∈ interior (body v z) →
      dualMatrix U.g q = (linearPart T)ᵀ *
        ((diagonal (corner T q₀ q))⁻¹ + S (corner T q₀ q)) * linearPart T) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ w ∈ Sobolev.domain T q₀ s, ∀ v : Four → ℝ,
      a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Sobolev.inverseBlock S w *ᵥ v)) ∧
    Sobolev.SmoothCoeff (Sobolev.domain T q₀ s) (Sobolev.inverseBlock S) := by
  intro S
  refine ⟨fun q _ hq => P.congruence hv dk U hU q hq, ?_, ?_⟩
  · have cs : ContinuousOn (S ∘ y) (closure (Sobolev.domain T q₀ s)) :=
      (P.cont dk F).comp y_smooth.continuous.continuousOn (fun w hw => ⟨hm hw,y_quadrant w⟩)
    obtain ⟨a,b,ha,_,he⟩ := block_elliptic hc L_continuous.continuousOn cs
      (fun w hw => P.positive hv dk hd U hU w (hm hw))
    exact ⟨a,ha,fun w hw v => (he w (subset_closure hw) v).2.1⟩
  · intro w hw
    have hy := hm (subset_closure hw)
    exact smoothInverse S w (P.smooth dk F ⟨hy,y_quadrant _⟩) (P.positive hv dk hd U hU w hy)

#print axioms Patch.positive
#print axioms Patch.geometry
end PolarVolumes.LocalLift
