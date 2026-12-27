import Results.EPathResidual

noncomputable section
namespace PolarVolumes.Lifted
open Filter ContinuousLinearMap
open scoped Topology ContDiff
set_option maxHeartbeats 1800000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem pathResidual_branch (D : X → Y) (L i : X →L[ℝ] Y) (n : X →L[ℝ] ℝ)
    (a b : Y) (r s : ℝ) (h0 : D 0 = 0) (hs : ∀ᶠ x in 𝓝 (0:X), ContDiffAt ℝ ∞ D x)
    (hd : HasFDerivAt D L 0) (B : (X × ℝ) ≃L[ℝ] (Y × ℝ))
    (hb : ∀ x d, B (x,d) = (L x + r • i x - d • a,n x)) :
    let F := pathResidual D i n a b r s
    F 0 = 0 ∧ (fderiv ℝ F 0 ∘L inr ℝ ℝ (X × ℝ)) = B.toContinuousLinearMap ∧
    ∃ u : ℝ → X × ℝ, u 0 = 0 ∧ ContinuousAt u 0 ∧
      HasDerivAt u (B.symm (-b,0)) 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ u t ∧ F (t,u t) = 0 ∧ n (u t).1 = 0) ∧
      ∀ᶠ z in 𝓝 (0:ℝ × X × ℝ), F z = 0 ↔ u z.1 = z.2 := by
  intro F
  have hz : F 0 = 0 := by simp [F,pathResidual,h0]
  have hp := pathResidual_partial D L i n a b r s hs hd B hb
  have hF := pathResidual_smooth D i n a b r s hs
  have hi : (fderiv ℝ F 0 ∘L inr ℝ ℝ (X × ℝ)).IsInvertible := by
    rw [show fderiv ℝ F 0 ∘L inr ℝ ℝ (X × ℝ) = B.toContinuousLinearMap from hp]
    exact ⟨B,rfl⟩
  obtain ⟨u,hu,hc,he,hj⟩ := smooth_implicit F hz hF hi
  have hd' := (he.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
  have he' : HasDerivAt (fun t => D (u t).1 + (r+s*t) • i (u t).1 + t • b - (u t).2 • a)
      0 0 := by
    apply (hasDerivAt_const (0:ℝ) (0:Y)).congr_of_eventuallyEq
    filter_upwards [he] with t ht using congrArg Prod.fst ht.2
  have hx : HasDerivAt (fun t => (u t).1) (deriv u 0).1 0 :=
    (fst ℝ X ℝ).hasFDerivAt.comp_hasDerivAt 0 hd'
  have hy : HasDerivAt (fun t => (u t).2) (deriv u 0).2 0 :=
    (snd ℝ X ℝ).hasFDerivAt.comp_hasDerivAt 0 hd'
  have hi' := hasDerivAt_id' (0:ℝ)
  have hD : HasFDerivAt D L (u 0).1 := by simpa [hu] using hd
  have hd'' := (((hD.comp_hasDerivAt 0 hx).add
    (((hi'.const_mul s).const_add r).smul (i.hasFDerivAt.comp_hasDerivAt 0 hx))).add
      (hi'.smul_const b)).sub (hy.smul_const a)
  have h1 := hd''.unique he'
  have h2 : HasDerivAt (fun t => n (u t).1) 0 0 := by
    apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [he] with t ht using congrArg Prod.snd ht.2
  have h3 := (n.hasFDerivAt.comp_hasDerivAt 0 hx).unique h2
  have h4 : B (deriv u 0) = (-b,0) := by
    change B ((deriv u 0).1,(deriv u 0).2) = _
    rw [hb]
    refine Prod.ext ?_ h3
    simp [hu] at h1
    exact add_eq_zero_iff_eq_neg.mp (by rw [sub_add_eq_add_sub]; exact h1)
  refine ⟨hz,hp,u,hu,hc,?_,?_,hj⟩
  · rw [← h4,B.symm_apply_apply]; exact hd'
  · filter_upwards [he] with t ht using ⟨ht.1,ht.2,congrArg Prod.snd ht.2⟩

#print axioms pathResidual_branch
end PolarVolumes.Lifted
