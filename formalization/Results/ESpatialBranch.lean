import Results.EImplicitSmooth
noncomputable section
namespace PolarVolumes.Spatial
open Filter Set Lifted Metric
open scoped ContDiff Topology
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16000

variable {H X Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem small_branch (J : Y →L[ℝ] X) (A : H × X → Y) (D : H × X → X)
    (hA : ContDiff ℝ ∞ A) (hD : ContDiff ℝ ∞ D)
    (ha : A 0 = 0) (hd : D 0 = 0)
    (da : HasFDerivAt (fun z : X => A (0,z)) (0 : X →L[ℝ] Y) 0)
    (dd : HasFDerivAt (fun z : X => D (0,z)) (0 : X →L[ℝ] X) 0) :
    ∃ U : H → X, U 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0:H), ContDiffAt ℝ ∞ U x) ∧
      ∀ᶠ z in 𝓝 (0:H × X), z.2 + D z = J (A z) → z.2 = U z.1 := by
  let F (z : H × X) := z.2 + D z - J (A z)
  have hf : ContDiff ℝ ∞ F := (contDiff_snd.add hD).sub (J.contDiff.comp hA)
  have h0 : F 0 = 0 := by simp [F,ha,hd]
  let i := ContinuousLinearMap.inr ℝ H X
  have d : HasFDerivAt (F ∘ i) (ContinuousLinearMap.id ℝ X) (0:X) := by
    refine (((hasFDerivAt_id (𝕜:=ℝ) (0:X)).add dd).sub
      (J.hasFDerivAt.comp 0 da)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro y
    simp
  have hi : (fderiv ℝ F 0 ∘L i).IsInvertible := by
    have j := (hf.differentiable (by simp) (i 0)).hasFDerivAt.comp 0 i.hasFDerivAt
    rw [map_zero] at j
    rw [j.unique d]
    exact ⟨ContinuousLinearEquiv.refl ℝ X,rfl⟩
  obtain ⟨U,e,_,g,h⟩ := smooth_implicit F h0 (Eventually.of_forall fun _ => hf.contDiffAt) hi
  refine ⟨U,e,g.mono fun _ h' => h'.1,?_⟩
  filter_upwards [h] with z hz he
  exact (hz.mp (sub_eq_zero.mpr he)).symm

#print axioms small_branch
end PolarVolumes.Spatial
