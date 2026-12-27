import Results.EImplicitSmooth
import Results.LiftedImplicit

noncomputable section
namespace PolarVolumes.Lifted
open Filter ContinuousLinearMap
open scoped Topology ContDiff
set_option maxHeartbeats 1500000
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Unknowns are the potential increment and the additive equation constant.
Use λ = 0 on I and λ = 3 on II. The second component is the reference integral. -/
def pathResidual (D : X → Y) (i : X →L[ℝ] Y) (n : X →L[ℝ] ℝ) (a b : Y)
    (r s : ℝ) (z : ℝ × X × ℝ) : Y × ℝ :=
  (D z.2.1 + (r + s*z.1) • i z.2.1 + z.1 • b - z.2.2 • a, n z.2.1)

theorem pathResidual_smooth (D : X → Y) (i : X →L[ℝ] Y) (n : X →L[ℝ] ℝ)
    (a b : Y) (r s : ℝ) (hs : ∀ᶠ x in 𝓝 (0:X), ContDiffAt ℝ ∞ D x) :
    ∀ᶠ z in 𝓝 (0:ℝ × X × ℝ), ContDiffAt ℝ ∞ (pathResidual D i n a b r s) z := by
  have ht : Tendsto (fun z : ℝ × X × ℝ => z.2.1) (𝓝 0) (𝓝 (0:X)) :=
    (continuous_snd.fst.tendsto 0)
  filter_upwards [ht.eventually hs] with z hz
  have h : ContDiffAt ℝ ∞ (fun v : ℝ × X × ℝ => D v.2.1) z :=
    hz.comp z (contDiffAt_snd.fst)
  unfold pathResidual
  exact (((h.add ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst)).smul
    (i.contDiff.contDiffAt.comp z contDiffAt_snd.fst))).add
      (contDiffAt_fst.smul contDiffAt_const)).sub
        (contDiffAt_snd.snd.smul contDiffAt_const)).prodMk
          (n.contDiff.contDiffAt.comp z contDiffAt_snd.fst)

theorem pathResidual_partial (D : X → Y) (L i : X →L[ℝ] Y) (n : X →L[ℝ] ℝ)
    (a b : Y) (r s : ℝ) (hs : ∀ᶠ x in 𝓝 (0:X), ContDiffAt ℝ ∞ D x)
    (hd : HasFDerivAt D L 0) (B : (X × ℝ) ≃L[ℝ] (Y × ℝ))
    (hb : ∀ x d, B (x,d) = (L x + r • i x - d • a,n x)) :
    fderiv ℝ (pathResidual D i n a b r s) 0 ∘L inr ℝ ℝ (X × ℝ) = B.toContinuousLinearMap := by
  let F := pathResidual D i n a b r s
  let j := inr ℝ ℝ (X × ℝ)
  have hF : DifferentiableAt ℝ F 0 :=
    (pathResidual_smooth D i n a b r s hs).self_of_nhds.differentiableAt (by simp)
  have hj : HasFDerivAt (F ∘ j) (fderiv ℝ F 0 ∘L j) 0 :=
    (show HasFDerivAt F (fderiv ℝ F 0) (j 0) by simpa using hF.hasFDerivAt).comp 0 j.hasFDerivAt
  have hx : HasFDerivAt (fun z : X × ℝ => z.1) (fst ℝ X ℝ) 0 := hasFDerivAt_fst
  have hy : HasFDerivAt (fun z : X × ℝ => z.2) (snd ℝ X ℝ) 0 := hasFDerivAt_snd
  have ht : HasFDerivAt (fun z : X × ℝ =>
      (D z.1 + r • i z.1 - z.2 • a,n z.1)) B.toContinuousLinearMap 0 := by
    refine ((((hd.comp 0 hx).add ((i.hasFDerivAt.comp 0 hx).const_smul r)).sub
      (hy.smul_const a)).prodMk (n.hasFDerivAt.comp 0 hx)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨x,d⟩
    simp [hb]
  apply hj.unique
  simpa [F,j,pathResidual,Function.comp_def] using ht

#print axioms pathResidual_partial
end PolarVolumes.Lifted
