import Results.LinkGram

noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open scoped ContDiff Topology Real Matrix

theorem representative (t : ℝ) :
    ∃ a ∈ Ico 0 (2*π), ∃ n : ℤ, t = a + n*(2*π) := by
  let n := ⌊t/(2*π)⌋
  have hp : 0 < 2*π := by positivity
  have h := (le_div_iff₀ hp).mp (Int.floor_le (t/(2*π)))
  have h' := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (t/(2*π)))
  refine ⟨t - n*(2*π),⟨sub_nonneg.mpr h,?_⟩,n,by ring⟩
  unfold n
  linarith

theorem unique_angle {a b : ℝ} (ha : a ∈ Ico 0 (2*π)) (hb : b ∈ Ico 0 (2*π))
    (n : ℤ) (h : a = b+n*(2*π)) : a = b := by
  have hp : 0 < 2*π := by positivity
  rcases lt_trichotomy n 0 with neg|rfl|pos
  · have e : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right e hp.le,ha.1,hb.2]
  · simpa using h
  · have e : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right e hp.le,hb.1,ha.2]

variable {K : Set Plane} (S : Solution K) (z : Plane)
variable {ι : Type} [Fintype ι] {v : ι → Vec} (P : Patch v)
open Toric

lemma separate {t u : W} (ht : t ∈ torus) (hu : u ∈ torus)
    (hv : ∀ i, (v i).2.2 = 1) (h : ∀ m : lattice v, χ t m.val = χ u m.val) : t = u := by
  have he (m : Vec) : χ t m = χ u m := by
    let e : Vec := (0,0,1)
    have hp (k) : 0 < ev (v k) e := by simp [ev,e,hv]
    obtain ⟨n,hn⟩ := shift_nonnegative v m e (fun i => (hp i).le)
      (fun i h' => ((hp i).ne' h').elim)
    have hv' : e ∈ lattice v := fun i => (hp i).le
    have hs : χ t (m+n • e) = χ u (m+n • e) := h ⟨_,hn⟩
    have hs' : χ t (n • e) = χ u (n • e) := h ⟨_,(lattice v).nsmul_mem hv' n⟩
    rw [χ_add ht,χ_add hu,hs'] at hs
    exact mul_right_cancel₀ (χ_ne hu _) hs
  funext i
  fin_cases i
  · simpa [χ] using he (1,0,0)
  · simpa [χ] using he (0,1,0)
  · simpa [χ] using he (0,0,1)

def sectionMap (p : Plane × Space) := P.write (P.expo (graph S z p.1 p.2))

theorem chart_inj : InjOn (sectionMap S z P) (univ ×ˢ angles) := by
  rintro ⟨s,a⟩ ⟨_,ha⟩ ⟨t,b⟩ ⟨_,hb⟩ eq
  have h : uniformize (graph S z s a) = uniformize (graph S z t b) := by
    apply separate (uniformize_torus _) (uniformize_torus _) P.hv
    intro m
    change P.write (P.expo (graph S z s a)) = P.write (P.expo (graph S z t b)) at eq
    rw [← P.expo_character _ m,← P.expo_character _ m,eq]
  have e (i) : liftX S z s i = liftX S z t i ∧ a i = b i := by
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrFun h i)
    have h1 := congrArg Complex.re hn
    have h2 := congrArg Complex.im hn
    simp [graph,Complex.div_ofNat_re,Complex.div_ofNat_im] at h1 h2
    exact ⟨by linarith,unique_angle (ha i trivial) (hb i trivial) n (by linarith)⟩
  have hs := congrArg (transverse z) (show liftX S z s = liftX S z t from funext fun i => (e i).1)
  rw [transX,transX] at hs
  refine Prod.ext ?_ (funext fun i => (e i).2)
  change s = t
  ext i
  have h' := congrFun hs i
  simp at h'
  linarith

variable {Φ : target v → ℝ}
  (he : ∀ w : W, ∀ y : target v, (∀ a, y.val a = χ (uniformize w) a.val) →
      Φ y = cone z S.potential (logReal w))
include he

omit he [Fintype ι] in
lemma recover (w : W) (h : 2 * cone z S.potential (logReal w) = 1) :
    liftX S z ((3:ℝ) • transverse z (logReal w)) = logReal w := by
  let x := logReal w
  let s := (3:ℝ) • transverse z x
  have e : Real.exp (x 2/3 + S.ψ s/3) = Real.exp (-Real.log 2) := by
    change 2 * Real.exp (x 2/3 + S.ψ s/3) = 1 at h
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]
    linarith
  have a : third S s = x 2 := by
    unfold third
    linarith [Real.exp_injective e]
  change liftX S z s = x
  ext i
  fin_cases i <;> simp [liftX,a] <;> simp [s,transverse]

theorem coordinates :
    BijOn (sectionMap S z P) (univ ×ˢ angles)
      {x | x ∈ Transfer.regularOrbit v ∧ 2 * Φ x = 1} := by
  refine ⟨?_,chart_inj S z P,?_⟩
  · rintro ⟨s,a⟩ _
    refine ⟨fun m => ?_,on_level S z P he s a⟩
    unfold sectionMap
    rw [P.expo_character]
    exact χ_ne (uniformize_torus _) _
  rintro x ⟨hr,hx⟩
  have ht : P.read x ∈ torus := by
    intro i
    have r (b) : P.ratio b x.val ≠ 0 := div_ne_zero (hr _) (pow_ne_zero _ (hr _))
    fin_cases i
    · exact r _
    · exact r _
    · exact hr P.w
  obtain ⟨w,hw⟩ := P.expo_onto ht
  have hew : P.write (P.expo w) = x := by rw [hw,P.write_read x (hr P.w)]
  have h : 2 * cone z S.potential (logReal w) = 1 := by
    rw [← he w _ (P.expo_character w),hew,hx]
  let s := (3:ℝ) • transverse z (logReal w)
  have e : liftX S z s = logReal w := recover S z w h
  choose a ha n hn using fun i => representative ((w i).im/2)
  have eq : uniformize w = uniformize (graph S z s a) := by
    funext i
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨n i,?_⟩
    apply Complex.ext <;> simp [graph,e,logReal,Complex.div_ofNat_re,Complex.div_ofNat_im]
    <;> linarith [hn i]
  refine ⟨(s,a),⟨trivial,fun i _ => ha i⟩,?_⟩
  change P.write (P.expo (graph S z s a)) = x
  rw [← hew]
  apply Subtype.ext
  funext m
  rw [P.expo_character,P.expo_character,eq]

#print axioms coordinates
end PolarVolumes.Analytic.LinkIntegral
