import Results.Contraction
noncomputable section
namespace PolarVolumes.Transverse.Compactness
open Area MeasureTheory Set Filter Oscillation Metric
open scoped Topology ContDiff

variable {K B : Set Plane} {x y : Plane} {a ρ : ℝ} {G f : Plane → ℝ}

def sample (B : Set Plane) (a : ℝ) (f : Plane → ℝ) (y : Plane) :=
  ∫ q in B, f (path y q a)

lemma sample_square (hB : IsCompact B) (hm : 0 < volume.real B)
    (hf : Continuous f) (a : ℝ) (y : Plane) :
    (sample B a f y)^2 ≤ volume.real B * ∫ q in B, f (path y q a)^2 := by
  have hc : Continuous (fun q => f (path y q a)) := by unfold path; fun_prop
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB.measure_lt_top⟩
  have e : (volume.restrict B).real univ = volume.real B := by simp [measureReal_def]
  exact e ▸ mean_square (volume.restrict B) (hc.continuousOn.integrableOn_compact hB)
    ((hc.pow 2).continuousOn.integrableOn_compact hB) (by rwa [e])

lemma affine (hB : IsCompact B) (ha : 0 < a) (y : Plane) (G : Plane → ℝ) :
    (∫ z in (fun q => path y q a) '' B, G z) =
      a^4 * ∫ q in B, G (path y q a) := by
  have hp : (fun q => path y q a) = contract y (a^2) := by
    funext q
    unfold path contract
    module
  rw [hp]
  simp_rw [congrFun hp]
  have e := integral_image_eq_integral_abs_det_fderiv_smul
    (f := contract y (a^2)) (f' := fun _ => a^2 • ContinuousLinearMap.id ℝ Plane)
    volume hB.measurableSet (fun x _ => (Oscillation.diff y _ x).hasFDerivWithinAt)
      (injection y (sq_pos_of_pos ha)).injOn G
  simp only [jac,abs_of_nonneg (sq_nonneg (a^2)),smul_eq_mul,integral_const_mul] at e
  rw [e]
  ring_nf

lemma translate (hr : 0 < ρ) (ha : 0 < a) (ha' : a ≤ 1/2)
    (h : dist x y < a^2 * ρ) :
    (fun q => path y q a) '' closedBall 0 ρ ⊆
      (fun q => path x q a) '' closedBall 0 (2*ρ) := by
  rintro _ ⟨q,hq,rfl⟩
  let d := ((1-a^2)/a^2) • (y-x)
  have hd : ‖d‖ ≤ ρ := by
    have hp : 0 ≤ 1 - a^2 := by nlinarith
    unfold d
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hp (sq_nonneg _)),
      ← dist_eq_norm,dist_comm,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos ha)]
    nlinarith [mul_nonneg (sq_nonneg a) (dist_nonneg (x:=x) (y:=y))]
  refine ⟨q+d,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right] at hq ⊢
    linarith [norm_add_le q d]
  · change path x (q+d) a = path y q a
    have hd' : a^2 • d = (1-a^2) • (y-x) := by
      unfold d
      rw [smul_smul,mul_div_cancel₀ _ (sq_pos_of_pos ha).ne']
    unfold path
    rw [add_sub_right_comm,smul_add,hd']
    module


lemma sample_bound (h : Convex ℝ K) (hk : IsCompact K) (hs : B ⊆ K) (hB : IsCompact B)
    (hm : 0 < volume.real B) (hf : Continuous f) (ha : 0 < a) (ha' : a ≤ 1/2)
    (hy : y ∈ K) :
    (sample B a f y)^2 ≤ volume.real B * ((∫ x in K, f x ^ 2) / a^4) := by
  apply (sample_square hB hm hf a y).trans
  apply mul_le_mul_of_nonneg_left _ hm.le
  rw [le_div_iff₀ (by positivity : 0 < a^4),mul_comm,
    ← affine hB ha y (fun z => f z^2)]
  refine setIntegral_mono_set ((hf.pow 2).continuousOn.integrableOn_compact hk)
    (Eventually.of_forall fun z => sq_nonneg _) (Eventually.of_forall fun z hz => ?_)
  obtain ⟨q,hq,rfl⟩ := hz
  exact mem_path h hy (hs hq) ⟨ha.le,by linarith⟩

lemma compare (hr : 0 < ρ) (ha : 0 < a) (ha' : a ≤ 1/2)
    (h : dist x y < a^2 * ρ) (hf : Continuous f) :
    (∫ q in closedBall 0 ρ, (f (path y q a) - f x)^2) ≤
      ∫ q in closedBall 0 (2*ρ), (f (path x q a) - f x)^2 := by
  let G := fun z => (f z - f x)^2
  have e := affine (isCompact_closedBall (0:Plane) (2*ρ)) ha x G
  have g := affine (isCompact_closedBall (0:Plane) ρ) ha y G
  have hg : Continuous G := by unfold G; fun_prop
  have hk := (isCompact_closedBall (0:Plane) (2*ρ)).image
    (show Continuous (fun q => path x q a) by unfold path; fun_prop)
  have hh := setIntegral_mono_set (hg.continuousOn.integrableOn_compact (μ:=volume) hk)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hz =>
      translate hr ha ha' h hz)
  rw [e,g] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

lemma local_estimate (hr : 0 < ρ) (ha : 0 < a) (ha' : a ≤ 1/2)
    (h : dist x y < a^2 * ρ) (hf : Continuous f) {δ : ℝ}
    (ht : |sample (closedBall 0 ρ) a f y| ≤ volume.real (closedBall (0:Plane) ρ) * δ) :
    volume.real (closedBall (0:Plane) ρ) * (f x)^2 ≤
      2 * volume.real (closedBall (0:Plane) ρ) * δ^2 +
      2 * ∫ q in closedBall 0 (2*ρ), (f (path x q a) - f x)^2 := by
  let B := closedBall (0:Plane) ρ
  let m := volume.real B
  have hm : 0 < m := ENNReal.toReal_pos (measure_closedBall_pos volume (0:Plane) hr).ne'
    (isCompact_closedBall _ _).measure_ne_top
  have he := sample_square (isCompact_closedBall 0 ρ) hm (hf.sub (continuous_const (y:=f x))) a y
  have hd := compare hr ha ha' h hf
  have hc : Continuous (fun q => f (path y q a)) := by unfold path; fun_prop
  have hi : IntegrableOn (fun q => f (path y q a)) B volume :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hi' : IntegrableOn (fun _ => f x) B volume := integrableOn_const
    (isCompact_closedBall _ _).measure_ne_top
  unfold B at hi hi'
  simp only [sample,Pi.sub_apply] at he
  rw [integral_sub hi hi',setIntegral_const,smul_eq_mul] at he
  let w := sample B a f y
  have hev : (w - m*f x)^2 ≤ m * ∫ q in closedBall 0 (2*ρ), (f (path x q a)-f x)^2 :=
    he.trans (mul_le_mul_of_nonneg_left hd hm.le)
  have hw : w^2 ≤ (m*δ)^2 := by
    rw [← sq_abs w]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  apply le_of_mul_le_mul_left _ hm
  change m * (m * (f x)^2) ≤ m * (2*m*δ^2 + _)
  nlinarith [sq_nonneg (2*w - m*f x)]


/-- Comparing two tests requires only their difference f. The sample set
is fixed by the compact target and a, independently of f. -/
theorem finite_test (h : Convex ℝ K) (hk : IsCompact K)
    (hr : 0 < ρ) (hs : closedBall 0 (2*ρ) ⊆ K)
    (ha : 0 < a) (ha' : a ≤ 1/2) :
    ∃ Y ⊆ K, Y.Finite ∧
    ∀ (f G : Plane → ℝ) (C δ : ℝ), ContDiff ℝ 1 f → Continuous G → (∀ z, 0 ≤ G z) → 0 ≤ C →
      (∀ q ∈ closedBall 0 (2*ρ), ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) a,
        t^2 * ‖fderiv ℝ f (path x q t)‖^2 ≤ C * G (path x q t)) →
      (∀ y ∈ Y, |sample (closedBall 0 ρ) a f y| ≤ volume.real (closedBall (0:Plane) ρ) * δ) →
      volume.real (closedBall (0:Plane) ρ) * (∫ x in K, (f x)^2) ≤
        volume.real K * (2 * volume.real (closedBall (0:Plane) ρ) * δ^2) +
        2 * (volume.real (closedBall (0:Plane) (2*ρ)) *
          (16 * a^2 * Metric.diam K^2 * C * ∫ y in K, G y)) := by
  obtain ⟨Y,hy,hfin,hcover⟩ := hk.finite_cover_balls (show 0 < a^2 * ρ by positivity)
  refine ⟨Y,hy,hfin,?_⟩
  intro f G C δ hf hg hn hc hb ht
  let B := closedBall (0:Plane) (2*ρ)
  let m := volume.real (closedBall (0:Plane) ρ)
  let b := fun (x q : Plane) => (f (path x q a) - f x)^2
  have fc := hf.continuous
  have bc : Continuous (Function.uncurry b) := by unfold Function.uncurry b path; fun_prop
  have hi : Integrable (Function.uncurry b) ((volume.restrict K).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact bc.continuousOn.integrableOn_compact (hk.prod (isCompact_closedBall _ _))
  have hs' : (∫ x in K, ∫ q in B, b x q) ≤
      volume.real B * (16 * a^2 * Metric.diam K^2 * C * ∫ y in K, G y) := by
    rw [integral_integral_swap hi,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on hi.integral_prod_right
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top) measurableSet_closedBall
      fun q hq => contraction h hk (hs hq) ha ha' hf hg hn hc (hb q hq)
  have h1 : IntegrableOn (fun x => m * (f x)^2) K volume :=
    ((fc.pow 2).continuousOn.integrableOn_compact hk).const_mul m
  have h2 : IntegrableOn (fun _ => 2*m*δ^2) K volume := integrableOn_const hk.measure_ne_top
  have h3 : IntegrableOn (fun x => 2 * ∫ q in B, b x q) K volume :=
    hi.integral_prod_left.const_mul _
  have h4 : (∫ x in K, m * (f x)^2) ≤ ∫ x in K, 2*m*δ^2 + 2 * ∫ q in B, b x q := by
    refine setIntegral_mono_on h1 (h2.add h3) hk.measurableSet fun x hx => ?_
    obtain ⟨y,hy',hh⟩ := mem_iUnion₂.mp (hcover hx)
    exact local_estimate hr ha ha' (mem_ball.mp hh) fc (ht y hy')
  rw [integral_const_mul,integral_add h2 h3,setIntegral_const,smul_eq_mul,integral_const_mul] at h4
  exact h4.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs' (by norm_num)))

#print axioms finite_test
end PolarVolumes.Transverse.Compactness
