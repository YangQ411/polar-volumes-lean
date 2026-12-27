import Mathlib.Analysis.Calculus.Deriv.Pow
import Results.FanBoundary
import Results.FanExtreme
import Results.PentagonExact
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.LinearCombination

/-! Global minimization and differential tests on a finite cyclic fan. -/
noncomputable section
namespace PolarVolumes.Area.Fan
open Set Filter Topology
variable {ι : Type} [Fintype ι] [Nonempty ι] (F : Fan ι)

def num (i : ι) := wedge (F.u (F.prev i)) (F.u i) / 2
def term (x : Plane) (i : ι) := F.num i / (F.slack (F.prev i) x * F.slack i x)
def model (x : Plane) := ∑ i, F.term x i

lemma model_eq (x : Plane) (hx : x ∈ interior F.body) : F.model x = F.polarArea x := by
  rw [F.area_formula x hx]
  exact Finset.sum_congr rfl (fun i _ => by unfold term num; ring)

lemma continuousOn_area : ContinuousOn F.polarArea (interior F.body) := by
  apply ContinuousOn.congr (f := F.model) _ (fun z h => (F.model_eq z h).symm)
  unfold model
  apply continuousOn_finsetSum
  intro i _
  have hs (i : ι) : Continuous (F.slack i) := by
    unfold slack dot
    fun_prop
  apply continuousOn_const.div ((hs (F.prev i)).continuousOn.mul (hs i).continuousOn)
  intro z hz
  have hp := (F.interior_iff _).mp hz
  exact (mul_pos (hp _) (hp _)).ne'

theorem attained (ho : (interior F.body).Nonempty) :
    ∃ x ∈ interior F.body, IsMinOn F.polarArea (interior F.body) x := by
  obtain ⟨o,ho⟩ := ho
  let S := {v ∈ interior F.body | F.polarArea v ≤ F.polarArea o}
  have hoS : o ∈ closure S := subset_closure ⟨ho,le_rfl⟩
  have hS : S ⊆ interior F.body := fun _ hx => hx.1
  have hT := closure_mono (hS.trans interior_subset)
  have hi : closure S ⊆ interior F.body := by
    intro z hz
    by_contra hn
    have : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
    have hb := (F.boundary z ⟨hT hz,hn⟩).mono_left (nhdsWithin_mono z hS)
    obtain ⟨w,hw,hg⟩ := (Eventually.and (show ∀ᶠ w in 𝓝[S] z, w ∈ S from self_mem_nhdsWithin) (hb.eventually (eventually_gt_atTop (F.polarArea o)))).exists
    exact hg.not_ge hw.2
  have hc : IsCompact (closure S) :=
    ((finite_range F.p).isCompact_convexHull ℝ).closure.of_isClosed_subset isClosed_closure hT
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn ⟨o,hoS⟩ (F.continuousOn_area.mono hi)
  refine ⟨x,hi hx,?_⟩
  intro z hz
  rcases le_total (F.polarArea z) (F.polarArea o) with le | le
  · exact hm (subset_closure ⟨hz,le⟩)
  · exact (hm hoS).trans le

def slope (i : ι) (v : Plane) := -dot v (F.u i)
def correction (x v : Plane) (i : ι) :=
  PentagonExact.correction (F.num i) (F.slack (F.prev i) x) (F.slack i x)
    (F.slope (F.prev i) v) (F.slope i v)

omit [Fintype ι] [Nonempty ι] in
lemma affine_slack (x v : Plane) (i : ι) (t : ℝ) :
    F.slack i (x + t • v) = F.slack i x + t * F.slope i v := by
  simp [slack,slope,dot]
  ring

lemma term_slope (x v : Plane) (i : ι) (hx : x ∈ interior F.body) :
    HasDerivAt (fun t : ℝ => F.term (x + t • v) i) (-F.correction x v i) 0 := by
  have hp := (F.interior_iff _).mp hx
  have he (j : ι) : HasDerivAt (fun t : ℝ => F.slack j (x + t • v)) (F.slope j v) 0 := by
    simp_rw [affine_slack]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (F.slope j v)).const_add (F.slack j x))
  have h := (hasDerivAt_const (0:ℝ) (F.num i)).div ((he (F.prev i)).mul (he i))
    (by simpa using (mul_pos (hp (F.prev i)) (hp i)).ne')
  convert h using 1
  all_goals try rfl
  simp only [Pi.mul_apply,zero_smul,add_zero,correction,PentagonExact.correction]
  ring

lemma area_slope (x v : Plane) (hx : x ∈ interior F.body) :
    HasDerivAt (fun t : ℝ => F.polarArea (x + t • v)) (∑ i, -F.correction x v i) 0 := by
  have hm : HasDerivAt (fun t : ℝ => F.model (x + t • v)) (∑ i, -F.correction x v i) 0 :=
    HasDerivAt.fun_sum (fun i _ => F.term_slope x v i hx)
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  apply hm.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually (isOpen_interior.eventually_mem
    (by simpa using hx : x + (0:ℝ) • v ∈ interior F.body))] with t ht
  exact (F.model_eq _ ht).symm

lemma stationary (x : Plane) (hx : x ∈ interior F.body)
    (hm : IsMinOn F.polarArea (interior F.body) x) (v : Plane) :
    ∑ i, F.correction x v i = 0 := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have hloc : IsLocalMin (fun t : ℝ => F.polarArea (x+t • v)) 0 := by
    filter_upwards [hc.continuousAt.eventually (isOpen_interior.eventually_mem
      (by simpa using hx : x + (0:ℝ) • v ∈ interior F.body))] with t ht
    simpa using hm ht
  simpa using hloc.hasDerivAt_eq_zero (F.area_slope x v hx)

omit [Fintype ι] [Nonempty ι] in
lemma independent (v : Plane) (i : ι) (h₁ : F.slope (F.prev i) v = 0)
    (h₂ : F.slope i v = 0) : v = 0 := by
  have hw := (F.pos i).ne'
  unfold slope dot at h₁ h₂
  apply plane_ext
  · apply mul_left_cancel₀ hw
    simp only [wedge,Pi.zero_apply]
    linear_combination (F.u (F.prev i) 1)*h₂ - (F.u i 1)*h₁
  · apply mul_left_cancel₀ hw
    simp only [wedge,Pi.zero_apply]
    linear_combination (F.u i 0)*h₁ - (F.u (F.prev i) 0)*h₂

theorem strictMinimum (x : Plane) (hx : x ∈ interior F.body)
    (hs : ∀ v, ∑ i, F.correction x v i = 0)
    (z : Plane) (hz : z ∈ interior F.body) (hn : z ≠ x) :
    F.polarArea x < F.polarArea z := by
  let v := z - x
  have e (j : ι) : F.slack j z = F.slack j x + F.slope j v := by
    simpa [v] using F.affine_slack x v j 1
  have hp := (F.interior_iff x).mp hx
  have hq (j : ι) : 0 < F.slack j x + F.slope j v := by
    rw [← e]
    exact (F.interior_iff z).mp hz j
  have h (i : ι) (_ : i ∈ Finset.univ) : F.term x i < F.term z i + F.correction x v i := by
    have hw : 0 < F.num i := div_pos (F.pos i) (by norm_num)
    obtain ⟨h₁,h₂⟩ := PentagonExact.pair_bound (hp (F.prev i)) (hp i) (hq _) (hq _) hw
    unfold term
    rw [e (F.prev i),e i]
    apply lt_of_le_of_ne h₁
    intro he
    obtain ⟨ha,hb⟩ := h₂ he
    exact hn (sub_eq_zero.mp (F.independent v i ha hb))
  have hl := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty h
  rw [Finset.sum_add_distrib,hs,add_zero] at hl
  rw [← F.model_eq x hx,← F.model_eq z hz]
  exact hl

theorem uniqueMinimum (ho : (interior F.body).Nonempty) :
    ∃! x, x ∈ interior F.body ∧ IsMinOn F.polarArea (interior F.body) x := by
  obtain ⟨x,hx,hm⟩ := F.attained ho
  refine ⟨x,⟨hx,hm⟩,?_⟩
  rintro z ⟨hz,hmz⟩
  by_contra h
  exact (F.strictMinimum x hx (F.stationary x hx hm) z hz h).not_ge (hmz hx)

/-- A denominator-cleared second derivative for a single wedge. -/
def curvature (x v : Plane) (i : ι) :=
  let a := F.slack (F.prev i) x
  let b := F.slack i x
  let c := b * F.slope (F.prev i) v
  let d := a * F.slope i v
  F.num i * (c^2 + d^2 + (c+d)^2) / (a*b)^3

lemma curvature_pos (x v : Plane) (hx : x ∈ interior F.body) (hv : v ≠ 0) (i : ι) :
    0 < F.curvature x v i := by
  have hp := (F.interior_iff x).mp hx
  have h : 0 < (F.slack i x * F.slope (F.prev i) v)^2 +
      (F.slack (F.prev i) x * F.slope i v)^2 := by
    by_cases hl : F.slope (F.prev i) v = 0
    · have hr : F.slope i v ≠ 0 := fun h => hv (F.independent v i hl h)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (mul_ne_zero (hp _).ne' hr))
    · exact add_pos_of_pos_of_nonneg
        (sq_pos_of_ne_zero (mul_ne_zero (hp _).ne' hl)) (sq_nonneg _)
  exact div_pos (mul_pos (div_pos (F.pos i) (by norm_num))
    (add_pos_of_pos_of_nonneg h (sq_nonneg _))) (pow_pos (mul_pos (hp _) (hp _)) 3)

lemma curvature_calc (a b c d w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun t : ℝ => -PentagonExact.correction w (a+t*c) (b+t*d) c d)
      (w*((b*c)^2 + (a*d)^2 + (b*c+a*d)^2)/(a*b)^3) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).mul_const c).const_add a)
  have j := (((hasDerivAt_id' (0:ℝ)).mul_const d).const_add b)
  have k := ((((j.mul_const c).add (h.mul_const d)).const_mul w).div
      ((h.mul j).pow 2) (by simpa using (pow_pos (mul_pos ha hb) 2).ne')).neg
  convert k using 1
  all_goals try rfl
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,one_mul,zero_mul,add_zero]
  field_simp
  ring

theorem hessian_positive (x v : Plane) (hx : x ∈ interior F.body) (hv : v ≠ 0) :
    0 < ∑ i, F.curvature x v i ∧
    HasDerivAt (deriv fun t : ℝ => F.polarArea (x+t • v)) (∑ i, F.curvature x v i) 0 := by
  refine ⟨Finset.sum_pos (fun i _ => F.curvature_pos x v hx hv i) Finset.univ_nonempty,?_⟩
  have hp := (F.interior_iff x).mp hx
  have dc (i : ι) : HasDerivAt (fun t : ℝ => -F.correction (x+t • v) v i)
      (F.curvature x v i) 0 := by
    simp only [correction,F.affine_slack]
    exact curvature_calc _ _ _ _ _ (hp _) (hp _)
  have h : HasDerivAt (fun t : ℝ => ∑ i, -F.correction (x+t • v) v i)
      (∑ i, F.curvature x v i) 0 := HasDerivAt.fun_sum (fun i _ => dc i)
  apply h.congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (isOpen_interior.eventually_mem
    (by simpa using hx : x + (0:ℝ) • v ∈ interior F.body))] with t ht
  have hd := F.area_slope (x+t • v) v ht
  rw [← sub_self t] at hd
  have he := hd.comp t (h := fun s : ℝ => s-t) (show HasDerivAt (fun s : ℝ => s-t) 1 t by
    simpa using (hasDerivAt_id' t).sub_const t)
  have eq (s : ℝ) : x+t • v + (s-t) • v = x+s • v := by
    rw [add_assoc,← add_smul,add_comm t,sub_add_cancel]
  simpa only [Function.comp_def,eq,mul_one] using he.deriv

end PolarVolumes.Area.Fan
