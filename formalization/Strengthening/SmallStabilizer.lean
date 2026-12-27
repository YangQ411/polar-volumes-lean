import Strengthening.RankCone
import Fwd.FanFacets
import Fwd.FanBridge
import Results.Diagram

noncomputable section
namespace Strengthening
open PolarVolumes PolarVolumes.Analytic LinkIntegral
open Set Reduction Geo.Forward Fwd Sharp RoundTwo.Gen Moment
open Area Transverse Comparison Analytic.Patch
open scoped Real
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 900000
set_option maxRecDepth 3500
variable {k : ℕ} {s : Param k ℤ}

theorem shell_wall (hs : Strict (point s)) (i : Index k) :
    ∃ x : shell (ray s), x.val i = 0 ∧ ∀ j, j ≠ i → x.val j ≠ 0 := by
  obtain ⟨a,ha,hp⟩ := singleActive hs i
  let f := fun j => row s j a
  let R := ∑ j, f j
  have hn (j) : 0 ≤ f j := ha.1 j
  have he : 0 < R := by
    refine Finset.sum_pos' (fun j _ => hn j) ⟨σ k i, Finset.mem_univ _, ?_⟩
    exact lt_of_lt_of_le zero_lt_one (hp _ (RoundTwo.Cyclic.rotate_ne k i))
  have hr : R⁻¹ • f ∈ Reduction.radial (ray s) := by
    refine ⟨⟨fun j => mul_nonneg (inv_pos.mpr he).le (hn j),?_⟩,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
      exact inv_mul_cancel₀ he.ne'
    exact (rowSpace _).smul_mem _ (Diagram.row_form (ray s) a)
  have eq := squared_param (ray s) _ hr 1
  refine ⟨⟨_,show squared _ ∈ Reduction.radial (ray s) by rw [eq]; exact hr⟩,?_,?_⟩
  · have e := congrFun eq i
    change ‖_‖^2 = R⁻¹ * row s i a at e
    simpa [ha.2] using e
  intro j hj h
  have e := congrFun eq j
  change ‖_‖^2 = R⁻¹ * row s j a at e
  have nz := mul_pos (inv_pos.mpr he) (zero_lt_one.trans_le (hp j hj))
  change Reduction.param _ _ = 0 at h
  rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at e
  exact nz.ne e

theorem one_ray (i : Index k) (u : ℝ) :
    radiansEquiv (β (ray s) (Pi.single i ((u/(2*Real.pi) : ℝ) : UnitAddCircle))) =
      P2B.wind (toLattice (ray s i)) u := by
  funext j
  rw [radiansEquiv_apply]
  change AddCircle.toCircle (∑ l, rays (ray s) l j •
    (Pi.single i ((u/(2*Real.pi) : ℝ) : UnitAddCircle) : Phase (Index k)) l) = _
  rw [Finset.sum_eq_single i, Pi.single_eq_same, ← AddCircle.coe_zsmul,
    AddCircle.toCircle_apply_mk]
  · change Circle.exp _ = Circle.exp (u * (rays (ray s) i j : ℝ))
    congr 1
    rw [zsmul_eq_mul]
    field_simp
  · intro l _ h
    rw [Pi.single_eq_of_ne h,smul_zero]
  simp

theorem wall_fixed (i : Index k) (x : shell (ray s)) (hx : x.val i = 0)
    (hne : ∀ j, j ≠ i → x.val j ≠ 0) (t : P2B.T) :
    (sectionT s).act (radiansEquiv.symm t) (Reduction.π (ray s) x) = Reduction.π (ray s) x ↔
      ∃ u : ℝ, P2B.wind (toLattice (ray s i)) u = t := by
  constructor
  · intro h
    let a := (sectionT s).lift (radiansEquiv.symm t)
    obtain ⟨g,hg⟩ := (π_eq (ray s)).mp
      (show Reduction.π _ (rotate (ray s) a x) = Reduction.π _ x from h)
    have eq : a - g.val = Pi.single i ((a - g.val) i) := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      rw [Pi.single_eq_of_ne hj,Pi.sub_apply,sub_eq_zero]
      exact (rotate_cancel _ hg j (hne j hj)).symm
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective ((a-g.val) i)
    refine ⟨r*(2*Real.pi),?_⟩
    rw [← one_ray, mul_div_cancel_right₀ _ (by positivity : 2*Real.pi ≠ 0)]
    change (r : UnitAddCircle) = _ at hr
    rw [hr,← eq,map_sub, AddMonoidHom.mem_ker.mp g.property,sub_zero,
      (sectionT s).proj,Homeomorph.apply_symm_apply]
  rintro ⟨u,rfl⟩
  rw [← one_ray,Homeomorph.symm_apply_apply,Splitting.lifted]
  apply congrArg (Reduction.π _)
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · simp [rotate,hj,hx]
  simp [rotate,Pi.single_eq_of_ne hj]



theorem level_fixed (hs : Strict (point s)) {z : Plane}
    {S : Solution (interior (body (ray s) z))} (c : ChartConclusion (ray s) z S)
    (i : Index k) :
    ∃ y : Section.level c.choose, ∀ t : P2B.T,
      Fwd.Realization.aa c (radiansEquiv.symm t) y = y ↔
      ∃ u : ℝ, P2B.wind (toLattice (ray s i)) u = t := by
  obtain ⟨x,hx,hne⟩ := shell_wall hs i
  obtain ⟨e,_,he,_⟩ := Fwd.equivariant hs
  let r : Radius := ⟨1,show (0:ℝ) < 1 from zero_lt_one⟩
  let q := (radialProduct (ray s)).symm (r,Reduction.π (ray s) x)
  let w := e q
  let y := Section.project (Section.potential_data (covered hs) c) w
  refine ⟨y,fun t => ?_⟩
  let b := radiansEquiv.symm t
  have st : twist b w = w ↔ ∃ u : ℝ, P2B.wind (toLattice (ray s i)) u = t := by
    unfold w q
    rw [← he,e.injective.eq_iff,radialAct_apply,(radialProduct (ray s)).symm.injective.eq_iff,
      Prod.mk.injEq,eq_self,true_and]
    exact wall_fixed i x hx hne t
  rw [← st]
  change (Fwd.Realization.aa c b y = y) ↔ _
  refine (Subtype.ext_iff (a1 := Fwd.Realization.aa c b y) (a2 := y)).trans ?_
  change twist b y.val = y.val ↔ _
  let a := -Section.time c.choose w
  have comm : twist b y.val = Analytic.Patch.radial z a (twist b w) := by
    apply Subtype.ext
    funext m
    change chi b m.val * (Analytic.Patch.radial z a w).val m = _
    rw [Section.radial_character,Section.radial_character]
    exact mul_left_comm _ _ _
  rw [comm]
  change Analytic.Patch.radial z a _ = Analytic.Patch.radial z a w ↔ _
  constructor
  · intro h
    have h' := congrArg (Analytic.Patch.radial z (-a)) h
    simpa only [Section.radial_add,neg_add_cancel,Section.radial_zero] using h'
  exact fun h => congrArg _ h

end Strengthening
