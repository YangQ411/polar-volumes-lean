import Results.HReebLift
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory Dynamics
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 440000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



theorem back_smooth (x : Domain) :
    ContDiffAt ℝ ∞ (readBack c cov hp P a e) (liftChart c cov hp P a e x) := by
  let L := liftChart c cov hp P a e
  let C := chart c cov hp P a
  let d := Section.potential_data cov c
  have hs (Q : Patch v) (y : W) (hy : y ∈ cylinder) :
      ContDiffAt ℝ ∞ (Section.potential c ∘ Q.write) y :=
    (c.choose_spec.2.2.2.2.2 Q y hy).1
  have hx : project d (P.write (L x)) ∈ C.source := by
    unfold L
    rw [lift_write,Section.project_level]
    exact C.map_target (chart_full c cov hp P a _)
  have ht := Section.smooth_in d hp hs P P a _ (lift_cyl c cov hp P a e x) hx
  exact (e.contDiff.contDiffAt.comp _ ht.snd : ContDiffAt ℝ ∞ (e ∘ _) _)

theorem back_Xi (x : Domain) :
    let L := liftChart c cov hp P a e
    fderiv ℝ (readBack c cov hp P a e) (L x) (Complex.I • P.eulerField z (L x)) =
      levelXi c cov hp P a e x := by
  intro L
  have h := fderiv_comp x ((back_smooth c cov hp P a e x).differentiableAt (by simp))
    (lift_diff c cov hp P a e x)
  rw [readBack_lift,fderiv_id] at h
  have hh := DFunLike.congr_fun h (levelXi c cov hp P a e x)
  rw [ContinuousLinearMap.comp_apply] at hh
  have he := levelXi_lift c cov hp P a e x
  dsimp only at he
  rw [he] at hh
  exact hh.symm

theorem levelXi_smooth : ContDiff ℝ ∞ (levelXi c cov hp P a e) := by
  let L := liftChart c cov hp P a e
  let B := readBack c cov hp P a e
  have hl : ContDiff ℝ ∞ L := lift_smooth c cov hp P a e
  have hi : ContDiff ℝ ∞ (fun x => Complex.I • P.eulerField z (L x)) := by
    apply contDiff_pi.mpr
    intro i
    simp only [Pi.smul_apply,eulerField]
    simp only [smul_eq_mul]
    exact contDiff_const.mul (contDiff_const.mul (contDiff_pi.mp hl i))
  have h : levelXi c cov hp P a e =
      (fun x => fderiv ℝ B (L x) (Complex.I • P.eulerField z (L x))) :=
    funext fun x => (back_Xi c cov hp P a e x).symm
  rw [h]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (((back_smooth c cov hp P a e x).fderiv_right (m:=∞) (by simp)).comp x
    hl.contDiffAt).clm_apply hi.contDiffAt

theorem level_orbit_derivative (l : UnitLevel c.choose) (s : ℝ)
    (hx : orbit c.choose c.choose_spec.2.1 z s l ∈ (chart c cov hp P a).source) :
    let γ := fun t => e (chart c cov hp P a (orbit c.choose c.choose_spec.2.1 z t l))
    HasDerivAt γ (levelXi c cov hp P a e (γ s)) s := by
  intro γ
  let τ := c.choose_spec.2.1
  let p : ℝ → level (Section.potential c) := fun t => orbit c.choose τ z t l
  let y := fun t => P.read (p t).val
  let L := liftChart c cov hp P a e
  have hp' (t : ℝ) : (p t).val ∈ P.source := by
    have h := (P.preserves (compact_torus
      (Flow.flow (Comparison.direction z) (Transfer.turns s))) l.val)
    rw [compact_act] at h
    change twist (Flow.flow (Comparison.direction z) (Transfer.turns t)) l.val ∈ P.source
    rw [← compact_act,P.preserves (compact_torus _)]
    exact h.mp hx.1
  have hL : L (γ s) = y s := by
    simp only [L,liftChart,γ,e.symm_apply_apply,(chart c cov hp P a).left_inv hx]
    rfl
  have he : γ = readBack c cov hp P a e ∘ y := by
    funext t
    change e (chart c cov hp P a (p t)) = e (chart c cov hp P a (project (Section.potential_data cov c) (P.write (P.read (p t).val))))
    rw [P.write_read _ (hp' t),Section.project_level _ (p t)]
  have hs : DifferentiableAt ℝ (readBack c cov hp P a e) (y s) := by
    rw [← hL]
    exact (back_smooth c cov hp P a e _).differentiableAt (by simp)
  have hv : HasDerivAt y (Complex.I • P.eulerField z (y s)) s := orbit_velocity τ P l s (hp' s)
  have h := hs.hasFDerivAt.comp_hasDerivAt s hv
  have e' := back_Xi c cov hp P a e (γ s)
  change fderiv ℝ (readBack c cov hp P a e) (L (γ s))
    (Complex.I • P.eulerField z (L (γ s))) = _ at e'
  rw [hL] at e'
  rw [e'] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall (congrFun he))

#print axioms level_orbit_derivative
#print axioms levelXi_smooth
end PolarVolumes.Analytic.LinkIntegral

