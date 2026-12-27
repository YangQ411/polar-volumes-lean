import Results.BoundaryRemainder
import Results.WeakCoefficients

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Input Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {i j : ι} {D : Set Plane}

structure Patch (v : ι → Vec) (z : Plane) (T : Plane ≃ₗ[ℝ] Plane)
    (q₀ : Plane) (i j : ι) (D : Set Plane) : Prop where
  distinct : i ≠ j
  matchLabels : Matches v z T q₀ i j
  domain : IsOpen D
  restPos : ∀ t ∈ D ∩ quadrant, ∀ l ∈ rest i j, 0 < Residual.labels v z (fromCorner T q₀ t) l

variable (P : Patch v z T q₀ i j D)
    {k : Plane → Plane} (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)

include P in
theorem Patch.incident (t : Plane) : let q := fromCorner T q₀ t
    Residual.labels v z q i = t 0 ∧ Residual.labels v z q j = t 1 := by
  simpa [fromCorner,corner] using P.matchLabels (fromCorner T q₀ t)

include P in
theorem Patch.mem {t : Plane} (ht : t ∈ D ∩ quadrant) :
    fromCorner T q₀ t ∈ body v z := by
  intro l
  change 0 ≤ Residual.labels v z (fromCorner T q₀ t) l
  by_cases hi : l = i
  · rw [hi,(P.incident t).1]
    exact ht.2 0
  by_cases hj : l = j
  · rw [hj,(P.incident t).2]
    exact ht.2 1
  exact (P.restPos t ht l (by simp [rest,hi,hj])).le

include P hv in
theorem Patch.inside {t : Plane} (ht : t ∈ D) (h : ∀ a, 0 < t a) :
    fromCorner T q₀ t ∈ interior (body v z) := by
  rw [open_target F v hv z]
  intro l
  change 0 < Residual.labels v z (fromCorner T q₀ t) l
  by_cases hi : l = i
  · rw [hi,(P.incident t).1]
    exact h 0
  by_cases hj : l = j
  · rw [hj,(P.incident t).2]
    exact h 1
  exact P.restPos t ⟨ht,fun a => (h a).le⟩ l (by simp [rest,hi,hj])

theorem fromCorner_smooth : ContDiff ℝ ∞ (fromCorner T q₀) :=
  T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add contDiff_const

include P in
theorem Patch.reference_smooth (F : Fan ι) {t : Plane} (ht : t ∈ D ∩ quadrant) (a b : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => referencePart v F z T q₀ i j x a b) t := by
  simp only [referencePart,Matrix.of_apply]
  refine ContDiffAt.sum (fun l hl => ContDiffAt.mul ?_ contDiffAt_const)
  refine contDiffAt_const.mul (ContDiffAt.inv ?_ (P.restPos _ ht l hl).ne')
  have hc : ContDiff ℝ ∞ (fun q => Residual.labels v z q l) := by
    unfold Residual.labels GoodCone.form lift dot
    fun_prop
  exact hc.contDiffAt.comp t fromCorner_smooth.contDiffAt

include P dk in
theorem Patch.smooth (F : Fan ι) {t : Plane} (ht : t ∈ D ∩ quadrant) (a b : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => remainder v F z T q₀ i j k x a b) t := by
  have ck (a b : Fin 2) : ContDiffAt ℝ ∞
      (fun x => dualMatrix k (fromCorner T q₀ x) a b) t :=
    (PolyCore.entry_smooth ((dk _ (P.mem ht)).fderiv_right (by simp)) a b).comp t
      fromCorner_smooth.contDiffAt
  simp only [remainder, Matrix.add_apply, inCorner, Matrix.mul_apply]
  apply (P.reference_smooth F ht a b).add
  refine ContDiffAt.sum (fun l _ => ContDiffAt.mul ?_ contDiffAt_const)
  exact ContDiffAt.sum (fun m _ => contDiffAt_const.mul (ck m l))

include P dk in
theorem Patch.cont (F : Fan ι) :
    ContinuousOn (remainder v F z T q₀ i j k) (D ∩ quadrant) := by
  exact continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b t ht =>
    (P.smooth dk F ht a b).continuousAt.continuousWithinAt

#print axioms Patch.mem
#print axioms Patch.inside
#print axioms Patch.smooth
#print axioms Patch.cont
end PolarVolumes.LocalLift
