import Disk
import TubeIFT

/-! Extend the transverse disk along the complementary circle and prove the
differential is invertible at its centre using the genuine orbit velocity. -/
noncomputable section
open P3A P2B P4 P6 Set Filter Topology Module
open scoped Manifold ContDiff
namespace P3
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
variable {d : Point X V} {b : E 3} {e : OpenPartialHomeomorph X V}

structure Motion (d : Point X V) : Prop where
  chart : d.A.c d.p = chartAt V d.p
  smooth : ∀ w : P3A.Z 3, ContMDiff ((𝓡 1).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞
    (fun z : Circle × X => loop3 w z.1 • z.2)

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 3000

omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] in
theorem Motion.ofSmooth2 (hc : d.A.c d.p = chartAt V d.p) (hs : Smooth2 X V) : Motion d := by
  refine ⟨hc,fun w => ?_⟩
  let f := (loop3 w).comp (MonoidHom.fst Circle Circle)
  have h : Continuous f := (loop3_cont w).comp continuous_fst
  exact (hs f h).comp ((contMDiff_fst.prodMk (contMDiff_const (c := (1 : Circle)))).prodMk
    contMDiff_snd)

omit [ChartedSpace V X] in
private theorem dimension (d : Point X V) : finrank ℝ V = 6 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ, d.dim, Complex.finrank_real_complex]

omit [ChartedSpace V X] in
private theorem spans (a : Frame d b) (y : V) :
    ∃ (t : ℝ) (z : D), t • d.v (ivec a.B.w) + a.L z = y := by
  let : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  let L : (ℝ × D) →ₗ[ℝ] V := {
    toFun u := u.1 • d.v (ivec a.B.w) + a.L u.2
    map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]; abel
    map_smul' r x := by simp [smul_smul,smul_add] }
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    obtain ⟨h,g⟩ := a.inject x.1 x.2 hx
    exact Prod.ext h g
  have hd : finrank ℝ (ℝ × D) = finrank ℝ V := by
    simp [D,P4.Z,Module.finrank_prod,Complex.finrank_real_complex, dimension d]
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi y
  exact ⟨u.1,u.2,hu⟩

omit [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X] in
private theorem splitMotion (a : Frame d b) (t : Circle) :
    (coordinates a.B).symm (t,1) = loop3 a.B.w t := by
  have h : (coordinates a.B).symm (t,1) = a.B.Q (t,1) := by
    apply (coordinates a.B).injective
    rw [MulEquiv.apply_symm_apply,coordinates_Q]
    rfl
  rw [h,a.B.split_eq,map_one,Subgroup.coe_one,mul_one]

private theorem motion_smooth (a : Frame d b) (he : Good d.p e) (hm : Motion d) :
    ∃ U : Set (Circle × D), IsOpen U ∧ (1,P4.center) ∈ U ∧
    ContMDiffOn model 𝓘(ℝ,V) ∞ (P4.extend (coordinates a.B) (disk a e)) U := by
  obtain ⟨r,hr,h⟩ := near a he
  let U : Set (Circle × D) := Prod.snd ⁻¹' Metric.ball P4.center r
  refine ⟨U, Metric.isOpen_ball.preimage continuous_snd, (show P4.center ∈ Metric.ball P4.center r from Metric.mem_ball_self hr), ?_⟩
  have hl : ContDiff ℝ ∞ (lin a) :=
    a.L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hσ : ContMDiffOn model 𝓘(ℝ,V) ∞ (fun x => disk a e x.2) U :=
    he.bw.comp (hl.contMDiff.comp contMDiff_snd).contMDiffOn (fun _ hx => h hx)
  have eq : P4.extend (coordinates a.B) (disk a e) =
      (fun z : Circle × X => loop3 a.B.w z.1 • z.2) ∘
      (fun x : Circle × D => (x.1,disk a e x.2)) := by
    funext x
    simp only [P4.extend,Function.comp_apply,splitMotion]
  rw [eq]
  exact (hm.smooth a.B.w).comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk hσ)

private abbrev origin : Circle × D := (1,P4.center)
private def orbitParam (t : ℝ) : Circle × D := (Circle.exp t,P4.center)
private def cross (z : D) : Circle × D := (1,z)

private theorem orbit_column (a : Frame d b) (he : Good d.p e) (hm : Motion d)
    {F : Circle × D → X} (hf : MDifferentiableAt model 𝓘(ℝ,V) F origin)
    (hF : F = P4.extend (coordinates a.B) (disk a e)) :
    ∃ u : EuclideanSpace ℝ (Fin 1) × D, mfderiv model 𝓘(ℝ,V) F origin u = d.v (ivec a.B.w) := by
  have h : MDifferentiableAt 𝓘(ℝ,ℝ) model orbitParam 0 :=
    ((contMDiff_circleExp (m := ∞)).prodMk (contMDiff_const (c := P4.center))).mdifferentiableAt
      (by simp)
  have hz : orbitParam 0 = origin := by simp [orbitParam,origin]
  have hp : (F ∘ orbitParam) 0 = d.p := by
    rw [Function.comp_apply,hz,hF]
    simp [P4.extend,splitMotion,disk_zero a he]
  refine ⟨mfderiv 𝓘(ℝ,ℝ) model orbitParam 0 (1 : ℝ), ?_⟩
  have eq := mfderiv_comp_apply_of_eq 0 hf h hz (1 : ℝ)
  have hh := hf.comp_of_eq 0 h hz
  rw [← eq,hh.mfderiv_abuse, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    writtenInExtChartAt,hp]
  have vel := d.velocity (ivec a.B.w)
  rw [hm.chart] at vel
  have q : F ∘ orbitParam = fun t => P2B.orbit (ivec a.B.w) t • d.p := by
    funext t
    simp only [Function.comp_apply,hF,orbitParam,P4.extend,splitMotion,loop3_exp,disk_zero a he]
    rfl
  change fderiv ℝ (⇑(chartAt V d.p) ∘ (F ∘ orbitParam)) 0 1 = _
  rw [q]
  change fderiv ℝ (fun t => chartAt V d.p (P2B.orbit (ivec a.B.w) t • d.p)) 0 1 = _
  rw [vel.hasFDerivAt.fderiv]
  exact one_smul _ _

private theorem disk_column (a : Frame d b) (he : Good d.p e)
    {F : Circle × D → X} (hf : MDifferentiableAt model 𝓘(ℝ,V) F origin)
    (hF : F = P4.extend (coordinates a.B) (disk a e)) (z : D) :
    ∃ u : EuclideanSpace ℝ (Fin 1) × D, mfderiv model 𝓘(ℝ,V) F origin u = a.L z := by
  have h : MDifferentiableAt 𝓘(ℝ,D) model cross P4.center :=
    ((contMDiff_const (c := (1 : Circle)) (n := ∞)).prodMk contMDiff_id).mdifferentiableAt
      (by simp)
  have hz : cross P4.center = origin := rfl
  have q : F ∘ cross = disk a e := by
    funext v
    simp [hF,cross,P4.extend,splitMotion]
  have hp : (F ∘ cross) P4.center = d.p := by rw [q,disk_zero a he]
  refine ⟨mfderiv 𝓘(ℝ,D) model cross P4.center z, ?_⟩
  have eq := mfderiv_comp_apply_of_eq P4.center hf h hz z
  have hh := hf.comp_of_eq P4.center h hz
  have eq' := mfderiv_comp_apply_of_eq P4.center he.der.mdifferentiableAt hh hp z
  rw [he.der.mfderiv] at eq'
  rw [← eq]
  refine eq'.symm.trans ?_
  have hl : HasFDerivAt (lin a) a.L P4.center :=
    a.L.hasFDerivAt.comp P4.center ((hasFDerivAt_id _).sub_const _)
  obtain ⟨r,hr,hm⟩ := near a he
  have hf' : HasFDerivAt (e ∘ F ∘ cross) a.L P4.center := by
    apply hl.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds P4.center hr] with v hv
    rw [q]
    exact e.right_inv (hm hv)
  rw [mfderiv_eq_fderiv,hf'.fderiv]
  rfl

variable [IsManifold 𝓘(ℝ,V) ∞ X]

/-- Transversality of the extended disk. The only circle path needed for the
rank calculation is the given 2π-periodic exponential. -/
theorem localOrbit (a : Frame d b) (he : Good d.p e) (hm : Motion d) :
    IsLocalDiffeomorphAt model 𝓘(ℝ,V) ∞
      (P4.extend (coordinates a.B) (disk a e)) (1,P4.center) := by
  let : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  obtain ⟨U,hU,hx,hs⟩ := motion_smooth a he hm
  let F := P4.extend (coordinates a.B) (disk a e)
  have hf : MDifferentiableAt model 𝓘(ℝ,V) F origin :=
    (hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  let L : (EuclideanSpace ℝ (Fin 1) × D) →L[ℝ] V := mfderiv model 𝓘(ℝ,V) F origin
  have surj : Function.Surjective L := by
    intro y
    obtain ⟨t,z,hy⟩ := spans a y
    obtain ⟨u,hu⟩ := orbit_column a he hm hf rfl
    obtain ⟨v,hv⟩ := disk_column a he hf rfl z
    change L u = _ at hu
    change L v = _ at hv
    refine ⟨t • u + v, ?_⟩
    rw [map_add,map_smul,hu,hv,hy]
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 1) × D) = finrank ℝ V := by
    simp [D,P4.Z,Module.finrank_prod,Complex.finrank_real_complex, dimension d]
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) hd).mpr surj
  let A := (LinearEquiv.ofBijective L.toLinearMap ⟨inj,surj⟩).toContinuousLinearEquiv
  exact P4.transverse hs hU hx A rfl

#check Motion.ofSmooth2
#print axioms Motion.ofSmooth2
#check localOrbit
#print axioms localOrbit
end P3
