import Results.TraceBounded
import Results.FanResidual
import Results.WeightCorrection

noncomputable section
namespace PolarVolumes.Gap.Trace
open Area Set Residual Transverse Transverse.Input
open scoped ContDiff Matrix
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {φ ψ : Plane → ℝ}

theorem legendre_matrix {K : Set Plane} (U : Barrier K) (A : Primal K φ U.q)
    (hφ : ContDiff ℝ ∞ φ) (x : Plane) :
    (hm φ x)⁻¹ = LinearMap.toMatrix' (fderiv ℝ U.g (U.q x)).toLinearMap := by
  obtain ⟨e,he⟩ := U.equivalence x
  rw [primal_matrix A hφ,(U.inverse_derivative x e he).fderiv,← he]
  apply Matrix.inv_eq_right_inv
  rw [← LinearMap.toMatrix'_comp]
  have eq : e.symm.toContinuousLinearMap.toLinearMap.comp e.toContinuousLinearMap.toLinearMap =
      (LinearMap.id : Plane →ₗ[ℝ] Plane) := by
    ext d
    simp
  rw [eq]
  simp

theorem reference_matrix (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (y : Plane) (hy : y ∈ interior (body v z)) :
    LinearMap.toMatrix' (fderiv ℝ (Reference.g v F z) y).toLinearMap =
      M (rows F z) (labels v z y) := by
  ext i j
  have h := hessian_action v F z hv y hy (e j)
  rw [e, Matrix.mulVec_single_one] at h
  exact (congrFun h i).symm

theorem fan_trace (U V : Barrier (body v z))
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (k : Plane → Plane) (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hu : U.g = Weight.grad v F z k) (hw : V.g = Reference.g v F z)
    (A : Primal (body v z) φ U.q) (B : Primal (body v z) ψ V.q)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hb : Residual.Bounded v F z)
    (hl : ∃ L : ℝ, 0 < L ∧ ∀ i x y,
      |Real.log (labels v z (V.q x) i) - Real.log (labels v z (V.q y) i)| ≤ L * ‖x - y‖) :
    ∃ A : ℝ, ∀ x, lap φ ψ x ≤ A := by
  obtain ⟨C,_,hc⟩ := hb
  obtain ⟨L,hL,hs⟩ := hl
  let l := fun x => labels v z (V.q x)
  let a := fun x => k (U.q x)
  let J := fun x => LinearMap.toMatrix' (fderiv ℝ k (U.q x)).toLinearMap
  have he (x : Plane) : V.q (x - a x) = U.q x := by
    have e := U.right x
    rw [hu,Weight.grad] at e
    have r := V.left (U.q x) (U.mem x)
    rw [hw] at r
    rw [show x - a x = Reference.g v F z (U.q x) by unfold a; exact sub_eq_iff_eq_add.mpr e.symm,r]
  have hD (x : Plane) : hm ψ x = (M (rows F z) (l x))⁻¹ := by
    rw [primal_matrix B hψ,← Weight.inverse_legendre,hw,reference_matrix hv _ (V.mem x)]
  obtain ⟨P,hP⟩ := V.compact.exists_bound_of_continuousOn
    (labels_continuous v z).continuousOn
  obtain ⟨W,hW⟩ := U.compact.exists_bound_of_continuousOn
    (f:=k) (fun y hy => (dk y hy).continuousAt.continuousWithinAt)
  obtain ⟨R,hR⟩ := U.compact.exists_bound_of_continuousOn
    (f:=fderiv ℝ k) (fun y hy => ((dk y hy).continuousAt_fderiv (by simp)).continuousWithinAt)
  refine bounded_trace (l:=l) (N:=rows F z) (J:=J) (W:=max W R) (C:=C) (P:=P)
    hφ hψ (full_rank v F z hv U.compact)
    (fun x => labels_pos v F z _ (V.mem x) hv) ?_ ?_ hL.le (fun x y i => hs i x y)
    a (fun x => (hW _ (interior_subset (U.mem x))).trans (le_max_left _ _)) ?_ ?_
  · intro x i
    exact (le_abs_self _).trans ((norm_le_pi_norm (l x) i).trans
      (hP _ (interior_subset (V.mem x))))
  · intro x k i
    rw [hD x]
    exact (hc _ (V.mem x)).2 k i
  · intro x j i
    let E := fderiv ℝ k (U.q x)
    change |E (e i) j| ≤ _
    refine (norm_le_pi_norm _ j).trans ((E.le_opNorm (e i)).trans ?_)
    rw [show ‖e i‖ = 1 by rw [e, Pi.norm_single, norm_one],mul_one]
    exact (hR _ (interior_subset (U.mem x))).trans (le_max_right _ _)
  · intro x
    rw [legendre_matrix U A hφ,hu,Weight.hessian v F z k hv dk _ (U.mem x)]
    unfold l
    rw [he x,← reference_matrix hv _ (U.mem x)]
    exact map_add LinearMap.toMatrix' _ _

#print axioms fan_trace
end PolarVolumes.Gap.Trace