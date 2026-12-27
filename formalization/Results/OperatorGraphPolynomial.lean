import Results.WeakPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
namespace PolarVolumes.PolyCore
open Area MeasureTheory Set Filter Transverse Linearization.Model
open scoped Topology ContDiff RealInnerProductSpace
variable {K : Set Plane}

def restriction (K : Set Plane) : poly →ₐ[ℝ] C(K, ℝ) where
  toFun f := ⟨fun x => f.val x.val,(smooth f).continuous.comp continuous_subtype_val⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma separates (K : Set Plane) : (restriction K).range.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i,hi⟩ : ∃ i, x.val i ≠ y.val i := by
    by_contra! he
    exact hxy (Subtype.ext (funext he))
  let f : poly := ⟨fun z => z i,coordinate i⟩
  exact ⟨_,⟨restriction K f,⟨f,rfl⟩,rfl⟩,hi⟩

lemma uniform_approx (hk : IsCompact K) (f : Plane → ℝ) (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) : ∃ q : poly, ∀ x ∈ K, |q.val x - f x| < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (restriction K).range (separates K) (K.domRestrict f) hf.domRestrict ε hε
  obtain ⟨q,hq⟩ := g.property
  refine ⟨q,fun x hx => ?_⟩
  have hh : ‖g.val ⟨x,hx⟩ - f x‖ < ε := hg ⟨x,hx⟩
  rw [← hq,Real.norm_eq_abs] at hh
  exact hh

lemma massMap_ae (hk : IsCompact K) (q : poly) : ⇑(massMap hk q) =ᵐ[volume.restrict K] q.val :=
  realize_ae hk tests.subtype (fun f => (tests_smooth f).continuous) (incl q)

theorem massMap_dense (hk : IsCompact K) : DenseRange (massMap hk) := by
  let μ : Measure Plane := volume.restrict K
  let : IsFiniteMeasure μ := ⟨by
    change volume.restrict K univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have hd : DenseRange (BoundedContinuousFunction.toLp 2 μ ℝ :
      (BoundedContinuousFunction Plane ℝ) →L[ℝ] L K ℝ) :=
    BoundedContinuousFunction.toLp_denseRange _ _ ℝ (p:=2) (by norm_num)
  intro y
  refine closure_minimal ?_ isClosed_closure (hd y)
  rintro _ ⟨f,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let M := ‖A hk one‖
  have hM : 0 < M + 1 := by unfold M; positivity
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε hM
  obtain ⟨q,hq⟩ := uniform_approx hk f f.continuous.continuousOn hδ
  refine ⟨massMap hk q,mem_range_self q,?_⟩
  rw [dist_comm,dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_mul_norm_of_ae_le_mul (c:=δ) (g:=A hk one) ?_) ?_
  · filter_upwards [Lp.coeFn_sub (massMap hk q) (BoundedContinuousFunction.toLp 2 μ ℝ f),
      massMap_ae hk q,BoundedContinuousFunction.coeFn_toLp 2 μ ℝ f,
      realize_ae hk tests.subtype (fun f => (tests_smooth f).continuous) one,
      ae_restrict_mem hk.measurableSet] with x hx hq' hf h1 hxK
    change (massMap hk q - BoundedContinuousFunction.toLp 2 μ ℝ f : L K ℝ) x =
      massMap hk q x - BoundedContinuousFunction.toLp 2 μ ℝ f x at hx
    change (A hk one) x = 1 at h1
    rw [hx,hq',hf,h1,norm_one,mul_one,Real.norm_eq_abs]
    exact (hq x hxK).le
  · change δ * M < ε
    calc
      _ < δ * (M + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
      _ = ε := div_mul_cancel₀ ε hM.ne'

#print axioms uniform_approx
#print axioms massMap_dense
end PolarVolumes.PolyCore