import Results.MaxTriangle

noncomputable section
namespace PolarVolumes.Transverse.Input
open Area ConeHessian Sublevel Set MeasureTheory Filter Topology

/-- Local extension of rays within a finite intersection of closed half-spaces. -/
def Expandable (K : Set Plane) :=
  ∀ y ∈ K, ∀ t : ℝ, 0 < t → ∀ᶠ z in 𝓝[K] y, y + t • (z-y) ∈ K

structure Target (K : Set Plane) : Prop where
  convex : Convex ℝ K
  compact : IsCompact K
  inside : (0:Plane) ∈ interior K
  balanced : PolarMoment.Balanced K
  extend : Expandable K

variable {K : Set Plane} {f f₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}

theorem expandable_body {ι : Type} [Fintype ι] (v : ι → PentagonToric.Vec) (u : Plane) :
    Expandable (body v u) := by
  intro y hy t ht
  apply eventually_all.mpr
  intro i
  let a := fun x => GoodCone.form (v i) (lift u x)
  have h : 0 ≤ a y := hy i
  rcases h.eq_or_lt with e|e
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hi : 0 ≤ a z := hz i
    have he : a (y+t • (z-y)) = (1-t)*a y+t*a z := by
      simp [a,GoodCone.form,lift,dot]
      ring
    change 0 ≤ a _
    rw [he,← e,mul_zero,zero_add]
    exact mul_nonneg ht.le hi
  · have hc : Continuous (fun z => a (y+t • (z-y))) := by
      unfold a GoodCone.form lift dot
      fun_prop
    exact hc.continuousWithinAt.eventually (lt_mem_nhds (by simpa using e :
      0 < a (y+t • (y-y)))) |>.mono (fun _ h' => le_of_lt h')

def dual (f : Plane → ℝ) (y : Plane) := ⨆ x, dot x y - f x

lemma dual_bdd (hg : Growth K f) {y : Plane} (hy : y ∈ K) :
    BddAbove (range fun x => dot x y - f x) := by
  obtain ⟨C,hC⟩ := hg.lower
  refine ⟨C,?_⟩
  rintro _ ⟨x,rfl⟩
  change dot x y - f x ≤ C
  rw [show dot x y = dot y x by simp [dot,mul_comm]]
  linarith [hC x y hy]

lemma fenchel (hg : Growth K f) {y : Plane} (hy : y ∈ K) (x : Plane) :
    dot x y - f x ≤ dual f y :=
  le_ciSup (dual_bdd hg hy) x

/-- Finite support growth controls every value of the conjugate. On the
boundary, local radial extension gives the missing upper semicontinuity. -/
theorem dual_continuous (he : Expandable K) (hg : Growth K f) :
    ContinuousOn (dual f) K := by
  intro y hy
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨x,hx⟩ := (lt_ciSup_iff (dual_bdd hg hy)).mp ha
    have hc : Continuous (fun z => dot x z - f x) := by unfold dot; fun_prop
    filter_upwards [self_mem_nhdsWithin,
      hc.continuousWithinAt.eventually (lt_mem_nhds hx)] with z hz h
    exact h.trans_le (fenchel hg hz x)
  · intro a ha
    obtain ⟨C,hC⟩ := hg.lower
    have hs : Continuous (fun t : ℝ => (1-t)*dual f y + t*C) := by fun_prop
    have hlt : ∀ᶠ t in 𝓝[>] (0:ℝ), (1-t)*dual f y + t*C < a :=
      hs.continuousWithinAt.eventually (gt_mem_nhds (by simpa using ha))
    obtain ⟨t,hta,ht,ht1⟩ := (hlt.and
      ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
        ((eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds))).exists
    filter_upwards [he y hy t⁻¹ (inv_pos.mpr ht)] with z hz
    apply lt_of_le_of_lt _ hta
    apply ciSup_le
    intro x
    have h₁ := mul_le_mul_of_nonneg_left (fenchel hg hy x) (sub_nonneg.mpr ht1.le)
    have h₂ := mul_le_mul_of_nonneg_left (hC x _ hz) ht.le
    have e : t*dot (y+t⁻¹ • (z-y)) x = dot x z - (1-t)*dot x y := by
      simp [dot]
      field_simp
      ring
    rw [e] at h₂
    linarith

structure Primal (K : Set Plane) (f : Plane → ℝ) (p : Plane → Plane) : Prop where
  grad : ∀ x, HasFDerivAt f (cot (p x)) x
  jac : Differentiable ℝ p
  positive : ∀ x d, d ≠ 0 → 0 < dot (fderiv ℝ p x d) d
  growth : Growth K f

namespace Primal
variable (A : Primal K f p)
include A

theorem diff : Differentiable ℝ f := fun x => (A.grad x).differentiableAt

theorem directional : Directional f p := by
  intro x d
  have he : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  exact (A.grad x).comp_hasDerivAt_of_eq 0 he (by simp)

omit A in
lemma matrix (x d : Plane) :
    step (LinearMap.toMatrix' (fderiv ℝ p x).toLinearMap) d = fderiv ℝ p x d := by
  let M := (fderiv ℝ p x).toLinearMap
  have he : (LinearMap.toMatrix' M).mulVec d = M d := LinearMap.toMatrix'_mulVec _ _
  rw [show fderiv ℝ p x d = M d from rfl,← he]
  funext i
  simp [step,dot,M,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem second : SecondOrder f p (fun x => LinearMap.toMatrix' (fderiv ℝ p x).toLinearMap) := by
  refine ⟨A.directional,?_⟩
  intro x d i
  rw [matrix]
  have he : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  exact hasDerivAt_pi.mp ((A.jac x).hasFDerivAt.comp_hasDerivAt_of_eq 0 he (by simp)) i

theorem strict : StrictConvexOn ℝ univ f :=
  strict_of_positive A.second (by intro x d hd; rw [matrix]; exact A.positive _ _ hd)
    A.diff.continuous

theorem image (T : Target K) : range p = interior K :=
  gradient_range T.convex ⟨0,T.inside⟩ A.growth A.diff.continuous A.directional A.strict

theorem injective : Function.Injective p := by
  intro x y e
  by_contra hn
  have h₁ := support_of_strict A.strict A.directional x y hn
  have h₂ := support_of_strict A.strict A.directional y x (Ne.symm hn)
  rw [e] at h₁
  simp [dot] at h₁ h₂
  linarith

theorem value (T : Target K) (x : Plane) : dual f (p x) = dot x (p x) - f x := by
  have h : p x ∈ K := interior_subset (by rw [← A.image T]; exact mem_range_self x)
  refine le_antisymm (ciSup_le ?_) (fenchel A.growth h x)
  intro y
  by_cases e : x = y
  · subst y; exact le_rfl
  have hs := support_of_strict A.strict A.directional x y e
  simp [dot] at hs ⊢
  linarith

theorem transform (T : Target K) : Oscillation.Transform K (dual f) f := by
  intro x
  constructor
  · intro y hy
    linarith [fenchel A.growth hy x]
  · refine ⟨p x,interior_subset (by rw [← A.image T]; exact mem_range_self x),?_⟩
    rw [A.value T]
    ring

theorem shift (b : ℝ) : Primal K (fun x => f x - b) p := by
  refine ⟨fun x => (A.grad x).sub_const b,A.jac,A.positive,?_⟩
  constructor
  · obtain ⟨C,hC⟩ := A.growth.lower
    exact ⟨C+b,fun x y hy => by linarith [hC x y hy]⟩
  · obtain ⟨C,hC⟩ := A.growth.upper
    refine ⟨C-b,?_⟩
    intro x
    obtain ⟨y,hy,he⟩ := hC x
    exact ⟨y,hy,by linarith⟩
end Primal

def jacobian (p : Plane → Plane) (x : Plane) := (fderiv ℝ p x).det

def jacMeasure (p : Plane → Plane) :=
  volume.withDensity (fun x => ENNReal.ofReal (jacobian p x))

namespace Primal
variable (A : Primal K f p)
include A

theorem det_pos (x : Plane) : 0 < jacobian p x := by
  let H := LinearMap.toMatrix' (fderiv ℝ p x).toLinearMap
  have hp (a : Plane) (ha : a ≠ 0) : 0 < dot (step H a) a := by
    unfold H
    rw [matrix]
    exact A.positive _ _ ha
  have h0 : 0 < H 0 0 := by
    have h := hp ![1,0] (fun h => by simpa using congrFun h 0)
    simpa [step,dot] using h
  let a : Plane := ![-H 0 1,H 0 0]
  have hn : a ≠ 0 := fun h => h0.ne' (congrFun h 1)
  have he : dot (step H a) a = H 0 0 * H.det := by simp [a,step,dot,Matrix.det_fin_two]; ring
  have pos : 0 < H.det := pos_of_mul_pos_right (he ▸ hp a hn) h0.le
  unfold H at pos
  rw [LinearMap.det_toMatrix'] at pos
  exact pos

theorem mass (T : Target K) :
    Integrable (jacobian p) ∧ (∫ x, jacobian p x) = volume.real K := by
  have e : volume.restrict (interior K) = volume.restrict K := by
    apply Measure.restrict_congr_set
    rw [ae_eq_set,sdiff_eq_empty.mpr interior_subset,measure_empty]
    exact ⟨rfl,measure_mono_null (sdiff_subset_sdiff subset_closure (Subset.refl _))
      (T.convex.addHaar_frontier volume)⟩
  have h₁ := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (f := p)
    (f' := fderiv ℝ p) volume MeasurableSet.univ
    (fun x _ => (A.jac x).hasFDerivAt.hasFDerivWithinAt) A.injective.injOn (fun _ => (1:ℝ))
  have h₂ := integral_image_eq_integral_abs_det_fderiv_smul (f := p)
    (f' := fderiv ℝ p) volume MeasurableSet.univ
    (fun x _ => (A.jac x).hasFDerivAt.hasFDerivWithinAt) A.injective.injOn (fun _ => (1:ℝ))
  have ab (x : Plane) : |(fderiv ℝ p x).det| = jacobian p x := abs_of_pos (A.det_pos x)
  simp only [image_univ,A.image T,IntegrableOn,e,Measure.restrict_univ,
    smul_eq_mul,ab,mul_one] at h₁ h₂
  rw [setIntegral_const,smul_eq_mul,mul_one] at h₂
  exact ⟨h₁.mp (integrableOn_const T.compact.measure_ne_top),h₂.symm⟩

theorem total (T : Target K) : jacMeasure p univ = volume K := by
  rw [jacMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (A.mass T).1
      (Eventually.of_forall fun x => (A.det_pos x).le),(A.mass T).2,measureReal_def,
    ENNReal.ofReal_toReal T.compact.measure_ne_top]

theorem jac_integral (T : Target K) (v : Plane → ℝ) :
    (∫ x, v x ∂jacMeasure p) = ∫ x, v x * jacobian p x := by
  rw [jacMeasure,integral_withDensity_eq_integral_toReal_smul₀
    (A.mass T).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (A.det_pos x).le,smul_eq_mul,mul_comm])

theorem diff_integrable (T : Target K) (B : Primal K f₀ p₀) :
    Integrable (fun x => f x - f₀ x) (jacMeasure p₀) := by
  have : IsFiniteMeasure (jacMeasure p₀) :=
    ⟨by rw [B.total T]; exact T.compact.measure_lt_top⟩
  obtain ⟨a,ha⟩ := A.growth.lower
  obtain ⟨b,hb⟩ := A.growth.upper
  obtain ⟨a₀,ha₀⟩ := B.growth.lower
  obtain ⟨b₀,hb₀⟩ := B.growth.upper
  refine Integrable.of_bound (A.diff.continuous.sub B.diff.continuous).aestronglyMeasurable
    (max (a₀+b) (a+b₀)) (Eventually.of_forall fun x => ?_)
  obtain ⟨y,hy,e⟩ := hb x
  obtain ⟨z,hz,h⟩ := hb₀ x
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith [ha x z hz,le_max_right (a₀+b) (a+b₀)],
    by linarith [ha₀ x y hy,le_max_left (a₀+b) (a+b₀)]⟩
end Primal

/-- Path II with the original unknown scalar, before translating the potential. -/
def Equation (f f₀ : Plane → ℝ) (p p₀ : Plane → Plane) (t c : ℝ) :=
  ∀ x, Real.log (jacobian p x / jacobian p₀ x) =
    Real.log (9 * Real.exp (-3 * f₀ x) / jacobian p₀ x) - 3*t*(f x - f₀ x) + c

def Normalized (f f₀ : Plane → ℝ) (p₀ : Plane → Plane) :=
  (∫ x, (f x - f₀ x) * jacobian p₀ x) = 0

theorem deshift (A : Primal K f p) (B : Primal K f₀ p₀)
    {c : ℝ} (he : Equation f f₀ p p₀ t c) (x : Plane) :
    jacobian p x = 9 * Real.exp (c - 3 * path f f₀ t x) := by
  have e := he x
  have h₉ : 0 < (9:ℝ) := by norm_num
  rw [Real.log_div (A.det_pos _).ne' (B.det_pos _).ne',
    Real.log_div (mul_pos h₉ (Real.exp_pos _)).ne' (B.det_pos _).ne',
    Real.log_mul h₉.ne' (Real.exp_pos _).ne',Real.log_exp] at e
  have h : Real.log (jacobian p x) = Real.log 9 + (c - 3 * path f f₀ t x) := by
    unfold path
    linarith
  simpa only [Real.exp_add,Real.exp_log (A.det_pos _),Real.exp_log h₉]
    using congrArg Real.exp h

theorem at_time (T : Target K) (A : Primal K f p) (B : Primal K f₀ p₀)
    (ht : t ∈ Ioo (0:ℝ) 1) {c : ℝ} (he : Equation f f₀ p p₀ t c) :
    AtTime K (fun x => f x - c / (3*t)) f₀ p p₀ t := by
  have C := A.shift (c / (3*t))
  refine ⟨T.convex,T.compact,T.inside,T.balanced,⟨ht.1.le,ht.2⟩,C.strict,B.strict,
    C.diff.continuous,B.diff.continuous,C.growth,B.growth,C.directional,B.directional,
    C.image T,B.image T,C.jac,B.jac.continuous,?_⟩
  intro x
  rw [path_shift f f₀ c ht.1 x]
  exact deshift A B he x

theorem uniform (T : Target K) (B : Primal K f₀ p₀) {s : ℝ} (hs : 0 < s) :
    ∃ M : ℝ, ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      t ∈ Ico s 1 → Primal K f p → Equation f f₀ p p₀ t c → Normalized f f₀ p₀ →
      ∀ x, |f x - f₀ x| ≤ M := by
  obtain ⟨M,hM⟩ := MaxTriangle.uniform_pathII T.compact T.inside hs B.growth
    (B.transform T) (dual_continuous T.extend B.growth) B.jac
  refine ⟨M,?_⟩
  intro t c f p ht A he hn x
  let b := c/(3*t)
  let F := fun y => f y - b
  have C : Primal K F p := A.shift b
  have h : AtTime K F f₀ p p₀ t := at_time T A B ⟨hs.trans_le ht.1,ht.2⟩ he
  have : IsFiniteMeasure (jacMeasure p₀) :=
    ⟨by rw [B.total T]; exact T.compact.measure_lt_top⟩
  have hp : 0 < (jacMeasure p₀).real univ := by
    rw [measureReal_def,B.total T]
    exact T.balanced.1
  refine hM t F (dual F) (fun a => f a-f₀ a) p b h ht.1 C.diff
    (dual_continuous T.extend C.growth) ?_ ?_ ?_ (jacMeasure p₀) hp
    (A.diff_integrable T B) ?_ x
  · intro y z hz
    rw [C.value T]
    linarith [fenchel C.growth hz y]
  · intro y
    rw [C.value T]
    ring
  · intro y
    unfold F
    ring
  · rw [B.jac_integral T]
    exact hn

theorem target {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι)
    (v : ι → PentagonToric.Vec)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    {z : Plane} (hz : z ∈ interior F.body)
    (hm : IsMinOn F.polarArea (interior F.body) z) : Target (body v z) := by
  obtain ⟨a,b,c,d⟩ := centered F v hv z hz hm
  exact ⟨a,b,c,d,expandable_body v z⟩

def Estimate (K : Set Plane) :=
  ∀ (f₀ : Plane → ℝ) (p₀ : Plane → Plane), Primal K f₀ p₀ →
  ∀ s : ℝ, 0 < s →
    ∃ M : ℝ, ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      t ∈ Ico s 1 → Primal K f p → Equation f f₀ p p₀ t c → Normalized f f₀ p₀ →
      ∀ x, |f x - f₀ x| ≤ M

theorem estimate (T : Target K) : Estimate K :=
  fun _ _ B _ hs => uniform T B hs

theorem pentagon :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) ∧
      Target (body PentagonToric.ray z) ∧ Estimate (body PentagonToric.ray z) := by
  obtain ⟨z,h,m⟩ := ReebSlice.pentagon
  have T := target _ _ GoodCone.Pentagon.dual_eq h.1 (minimum _ h)
  exact ⟨z,h,m,T,estimate T⟩

theorem hexagon :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
      Target (body HexagonToric.ray ![1,3*a]) ∧ Estimate (body HexagonToric.ray ![1,3*a]) := by
  obtain ⟨a,ha,he,h,m⟩ := ReebSlice.hexagon
  have T := target _ _ GoodCone.Hexagon.dual_eq h.1 (minimum _ h)
  exact ⟨a,ha,he,h,m,T,estimate T⟩

#print axioms expandable_body
#print axioms dual_continuous
#print axioms Primal.image
#print axioms Primal.value
#print axioms Primal.transform
#print axioms Primal.mass
#print axioms Primal.total
#print axioms Primal.jac_integral
#print axioms Primal.diff_integrable
#print axioms deshift
#print axioms at_time
#print axioms uniform
#print axioms pentagon
#print axioms hexagon
end PolarVolumes.Transverse.Input

