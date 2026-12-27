import Results.MeasuredLink

noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix Classical

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q : Patch v) (a : U)

variable (e : Coord ≃L[ℝ] Domain)

theorem chart_full (t : Coord) : t ∈ (chart c cov hp P a).target :=
  ⟨⟨mem_univ _,mem_univ _,mem_univ _⟩,mem_univ _⟩

theorem lift_cyl (x : Domain) : liftChart c cov hp P a e x ∈ cylinder :=
  P.chart.map_source (Section.writeLevel_source P (Section.potential_data cov c) _)

theorem lift_write (x : Domain) :
    P.write (liftChart c cov hp P a e x) = ((chart c cov hp P a).symm (e.symm x)).val :=
  P.write_read _ (Section.writeLevel_source P (Section.potential_data cov c) _)

theorem lift_smooth : ContDiff ℝ ∞ (liftChart c cov hp P a e) := by
  let d := Section.potential_data cov c
  have hs (Q : Patch v) (y : W) (hy : y ∈ cylinder) :
      ContDiffAt ℝ ∞ (Section.potential c ∘ Q.write) y :=
    (c.choose_spec.2.2.2.2.2 Q y hy).1
  have he (y : Domain) : Section.forward d hp P a (0,e.symm y) =
      ((chart c cov hp P a).symm (e.symm y)).val := Section.radial_zero _ _
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have hq : Section.forward d hp P a (0,e.symm y) ∈ P.source := by
    rw [he]
    exact Section.writeLevel_source P d _
  have hf := Section.smooth_out d hp hs P P a (0,e.symm y) hq
  have hg : ContDiffAt ℝ ∞ (fun t : Domain => ((0:ℝ),e.symm t)) y :=
    by fun_prop
  apply (hf.comp y hg).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => congrArg P.read (he t).symm

def readBack (y : W) :=
  e (chart c cov hp P a (project (Section.potential_data cov c) (P.write y)))

theorem readBack_lift : readBack c cov hp P a e ∘ liftChart c cov hp P a e = id := by
  funext t
  simp only [Function.comp_apply,readBack,lift_write,Section.project_level,
    (chart c cov hp P a).right_inv (chart_full c cov hp P a (e.symm t)),e.apply_symm_apply,id_eq]

theorem lift_injective (x : Domain) : Function.Injective (fderiv ℝ (liftChart c cov hp P a e) x) := by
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
  have hf : DifferentiableAt ℝ (readBack c cov hp P a e) (L x) :=
    e.differentiableAt.comp _ (ht.snd.differentiableAt (by simp))
  have hd := fderiv_comp x hf (lift_diff c cov hp P a e x)
  rw [readBack_lift,fderiv_id] at hd
  intro u w he
  have eq := congrArg (fderiv ℝ (readBack c cov hp P a e) (L x)) he
  change (fderiv ℝ (readBack c cov hp P a e) (L x) ∘L fderiv ℝ L x) u =
    (fderiv ℝ (readBack c cov hp P a e) (L x) ∘L fderiv ℝ L x) w at eq
  rw [← hd] at eq
  exact eq

def levelMetric (x u w : Domain) : ℝ :=
  let L := liftChart c cov hp P a e
  normalizedMetric (c.choose ∘ P.write) (L x) (fderiv ℝ L x u) (fderiv ℝ L x w)

theorem metric_pos (x u : Domain) (hu : u ≠ 0) : 0 < levelMetric c cov hp P a e x u u := by
  have hne : fderiv ℝ (liftChart c cov hp P a e) x u ≠ 0 :=
    fun h => hu (lift_injective c cov hp P a e x (h.trans (map_zero _).symm))
  exact ((c.choose_spec.2.2.2.2.2 P _ (lift_cyl c cov hp P a e x)).2.2.2.1 _ hne).1

theorem metric_symmetric (x u w : Domain) :
    levelMetric c cov hp P a e x u w = levelMetric c cov hp P a e x w u :=
  metric_symm ((c.choose_spec.2.2.2.2.2 P _ (lift_cyl c cov hp P a e x)).1.of_le (by simp)) _ _

theorem metric_smooth (u w : Domain) : ContDiff ℝ ∞ (fun x => levelMetric c cov hp P a e x u w) := by
  let L := liftChart c cov hp P a e
  have hl := lift_smooth c cov hp P a e
  have hd : ContDiff ℝ ∞ (fderiv ℝ L) := hl.fderiv_right (by simp)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hs := (c.choose_spec.2.2.2.2.2 P _ (lift_cyl c cov hp P a e x)).1
  have hm : ContDiffAt ℝ ∞ (normalizedMetric (c.choose ∘ P.write)) (L x) := by
    have h₂ : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ (c.choose ∘ P.write))) (L x) :=
      (hs.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
    unfold normalizedMetric
    fun_prop
  exact ((hm.comp x hl.contDiffAt).clm_apply
    ((hd.clm_apply contDiff_const).contDiffAt)).clm_apply ((hd.clm_apply contDiff_const).contDiffAt)

variable (b : U) (g : Coord ≃L[ℝ] Domain)

def switch (x : Domain) :=
  g (chart c cov hp Q b ((chart c cov hp P a).symm (e.symm x)))

def valid : Set Domain :=
  e.symm ⁻¹' Section.inter P Q (Section.potential_data cov c) hp a b

theorem valid_open : IsOpen (valid c cov hp P Q a e b) :=
  ((chart c cov hp P a).symm.trans (chart c cov hp Q b)).open_source.preimage e.symm.continuous

theorem valid_over {x : Domain} (h : x ∈ valid c cov hp P Q a e b) :
    liftChart c cov hp P a e x ∈ P.overlap Q := by
  refine ⟨lift_cyl c cov hp P a e x,?_⟩
  change P.write (liftChart c cov hp P a e x) ∈ Q.source
  rw [lift_write]
  exact h.2.1

theorem switch_smooth {x : Domain} (h : x ∈ valid c cov hp P Q a e b) :
    ContDiffAt ℝ ∞ (switch c cov hp P Q a e b g) x := by
  have ht := Section.transition_smooth P Q (Section.potential_data cov c) hp a b (e.symm x) h
  exact g.contDiff.contDiffAt.comp x (ht.comp x e.symm.contDiff.contDiffAt)

theorem switch_eq {x : Domain} (h : x ∈ valid c cov hp P Q a e b) :
    liftChart c cov hp Q b g (switch c cov hp P Q a e b g x) =
    P.transition Q (liftChart c cov hp P a e x) := by
  have hy : (chart c cov hp P a).symm (e.symm x) ∈ (chart c cov hp Q b).source := h.2
  rw [switch,Patch.transition,lift_write]
  unfold liftChart
  rw [g.symm_apply_apply,(chart c cov hp Q b).left_inv hy]

theorem switch_deriv {x : Domain} (h : x ∈ valid c cov hp P Q a e b) (u : Domain) :
    let A := switch c cov hp P Q a e b g
    let L := liftChart c cov hp P a e
    let R := liftChart c cov hp Q b g
    fderiv ℝ R (A x) (fderiv ℝ A x u) =
      fderiv ℂ (P.transition Q) (L x) (fderiv ℝ L x u) := by
  intro A L R
  have hw : R ∘ A =ᶠ[𝓝 x] P.transition Q ∘ L := by
    filter_upwards [(valid_open c cov hp P Q a e b).eventually_mem h] with t ht
    exact switch_eq c cov hp P Q a e b g ht
  have hA : DifferentiableAt ℝ A x := (switch_smooth c cov hp P Q a e b g h).differentiableAt (by simp)
  have hL : DifferentiableAt ℝ L x := lift_diff c cov hp P a e _
  have hR : DifferentiableAt ℝ R (A x) := lift_diff c cov hp Q b g _
  have ht : DifferentiableAt ℂ (P.transition Q) (L x) :=
    (P.analytic_transition Q _ (valid_over c cov hp P Q a e b h)).differentiableAt
  have hh := hw.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x hR hA,fderiv_comp x (ht.restrictScalars ℝ) hL,
    ht.fderiv_restrictScalars ℝ] at hh
  exact DFunLike.congr_fun hh u

theorem metric_overlap {x : Domain} (h : x ∈ valid c cov hp P Q a e b) (u w : Domain) :
    let A := switch c cov hp P Q a e b g
    levelMetric c cov hp P a e x u w =
      levelMetric c cov hp Q b g (A x) (fderiv ℝ A x u) (fderiv ℝ A x w) := by
  have hx := valid_over c cov hp P Q a e b h
  have h₁ := (c.choose_spec.2.2.2.2.2 P _ hx.1).1.of_le (m:=2) (by simp)
  have h₂ := (c.choose_spec.2.2.2.2.2 Q _ (P.in_target Q hx)).1.of_le (m:=2) (by simp)
  have hd := fun v => switch_deriv c cov hp P Q a e b g h v
  dsimp only [levelMetric]
  rw [hd u,hd w,switch_eq c cov hp P Q a e b g h]
  exact (P.normalized_overlap Q c.choose hx h₂ h₁ _ _).2

#print axioms metric_overlap
#print axioms metric_pos
#print axioms metric_smooth
#print axioms metric_symmetric
end PolarVolumes.Analytic.LinkIntegral
