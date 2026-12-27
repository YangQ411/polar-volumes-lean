import Geo.ExtendMoment

noncomputable section
open P3 P3A P2B Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo.Extend
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000

variable {X V D : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  {d : Base X V} {b : E 3} {M : X → P6.Dual} {r : X → ℝ}
  {e : OpenPartialHomeomorph X V}


theorem freeSmooth (q : RawFree d) (a : Reps d b M q.e) :
    ContDiffOn ℝ ∞ (freeRead q M) (Metric.ball 0 q.R) :=
  readout_smooth a _ _ q.near

theorem sideSmooth (q : RawSide d) (a : Reps d b M q.e) :
    ContDiffOn ℝ ∞ (sideRead q M) (Metric.ball 0 q.R) :=
  readout_smooth a _ _ q.near

theorem sideChange_deriv (q : RawSide d) (a : Reps d b M q.e)
    {c : sideDisk → ℝ} (hc : ContDiffAt ℝ ∞ c 0) (hp : 0 < c 0) (z : sideDisk) :
    fderiv ℝ (sideChange q M c) 0 z =
      (fderiv ℝ (sideRead q M) 0 z, Real.sqrt (c 0) • z.2) := by
  have hf := (((sideSmooth q a).contDiffAt (Metric.ball_mem_nhds _ q.tube.pos)).differentiableAt
    (by simp)).hasFDerivAt
  have hs := ((hc.sqrt hp.ne').differentiableAt (by simp)).hasFDerivAt
  let L := ContinuousLinearMap.snd ℝ (E 2) ℂ
  have he := hf.prodMk (hs.smul L.hasFDerivAt)
  rw [show fderiv ℝ (sideChange q M c) 0 = _ from he.fderiv]
  simp [L]

theorem sideChange_injective (q : RawSide d) (a : Reps d b M q.e)
    {c : sideDisk → ℝ} (hc : ContDiffAt ℝ ∞ c 0) (hp : 0 < c 0) :
    Function.Injective (fderiv ℝ (sideChange q M c) 0) := by
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (sideChange q M c) 0).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨y,z⟩ h
  change fderiv ℝ (sideChange q M c) 0 (y,z) = 0 at h
  rw [sideChange_deriv q a hc hp] at h
  have hz := (smul_eq_zero.mp (show Real.sqrt (c 0) • z = 0 from congrArg Prod.snd h)).resolve_left
    (Real.sqrt_pos.mpr hp).ne'
  subst z
  exact Prod.ext (side_read_kernel q a y (congrArg Prod.fst h)) rfl

theorem localChange [FiniteDimensional ℝ D] [CompleteSpace D] {f : D → D} {U : Set D}
    (hs : ContDiffOn ℝ ∞ f U) (ho : IsOpen U) (hm : (0:D) ∈ U)
    (hi : Function.Injective (fderiv ℝ f 0)) :
    IsLocalDiffeomorphAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ f 0 := by
  let L := (fderiv ℝ f 0).toLinearMap
  let A := (L.linearEquivOfInjective hi rfl).toContinuousLinearEquiv
  have hA : (A : D →L[ℝ] D) = fderiv ℝ f 0 :=
    ContinuousLinearMap.ext fun w =>
      LinearMap.linearEquivOfInjective_apply (f := L) hi rfl w
  apply P4.transverse hs.contMDiffOn ho hm A
  rw [mfderiv_eq_fderiv]
  exact hA

theorem freeIFT (q : RawFree d) (a : Reps d b M q.e) :
    IsLocalDiffeomorphAt 𝓘(ℝ,E 3) 𝓘(ℝ,E 3) ∞ (freeRead q M) 0 :=
  localChange (freeSmooth q a) Metric.isOpen_ball (Metric.mem_ball_self q.tube.pos)
    (free_read_injective q a)

theorem sideIFT (q : RawSide d) (a : Reps d b M q.e)
    {c : sideDisk → ℝ} {U : Set sideDisk} (hc : ContDiffOn ℝ ∞ c U)
    (ho : IsOpen U) (hm : (0:sideDisk) ∈ U) (hp : 0 < c 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ,sideDisk) 𝓘(ℝ,sideDisk) ∞ (sideChange q M c) 0 := by
  let O := Metric.ball (0:sideDisk) q.R ∩ (U ∩ c ⁻¹' Ioi 0)
  have op : IsOpen O := Metric.isOpen_ball.inter
    (hc.continuousOn.isOpen_inter_preimage ho isOpen_Ioi)
  have mem : (0:sideDisk) ∈ O := ⟨Metric.mem_ball_self q.tube.pos,hm,hp⟩
  have pos (z : sideDisk) (hz : z ∈ O) : 0 < c z := hz.2.2
  have hd : ContDiffOn ℝ ∞ c O := hc.mono (fun _ h => h.2.1)
  have h : ContDiffOn ℝ ∞ (sideChange q M c) O :=
    ((sideSmooth q a).mono inter_subset_left).prodMk
      ((hd.sqrt (fun z hz => (pos z hz).ne')).smul contDiff_snd.contDiffOn)
  exact localChange h op mem (sideChange_injective q a (hc.contDiffAt (ho.mem_nhds hm)) hp)

end Geo.Extend
#print axioms Geo.Extend.freeIFT
#print axioms Geo.Extend.sideIFT
#print axioms Geo.Extend.sideChange_deriv
