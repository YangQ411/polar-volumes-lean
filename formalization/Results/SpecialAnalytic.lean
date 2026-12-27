import Results.FacetFan
import Results.StrictRows
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
namespace PolarVolumes.Special
open PolarVolumes.Incidence PolarVolumes.Area PolarVolumes.Fields
open Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] [Nonempty ι] (σ : Equiv.Perm ι)

abbrev Rows (ι : Type) := ι → ℝ × ℝ
abbrev Space (ι : Type) := Rows ι × Plane

def moments (a : Rows ι) (x : Plane) : Plane :=
  ![moment σ (chart a (xy x)) Prod.fst, moment σ (chart a (xy x)) Prod.snd]

def aug (z : Space ι) : Space ι := (z.1,moments σ z.1 z.2)

omit [Nonempty ι] in
lemma chart_CD (z : Space ι) (hz : ∀ i, 0 < gap z.1 i (xy z.2)) :
    ContDiffAt ℝ ω (fun w : Space ι => chart w.1 (xy w.2)) z := by
  have hn (i : ι) : 1 - paired (z.1 i) (xy z.2) ≠ 0 := (hz i).ne'
  apply contDiffAt_pi.mpr
  intro i
  have hi : ContDiffAt ℝ ω (fun w : Space ι => (1 - paired (w.1 i) (xy w.2))⁻¹) z := by
    apply ContDiffAt.inv (f := fun w : Space ι => 1 - paired (w.1 i) (xy w.2))
    · unfold paired xy
      fun_prop
    · exact hn i
  simp only [chart,scale,Ring.inverse_eq_inv]
  exact (hi.mul (by fun_prop)).prodMk (hi.mul (by fun_prop))

omit [Nonempty ι] in
lemma aug_CD (z : Space ι) (hz : ∀ i, 0 < gap z.1 i (xy z.2)) :
    ContDiffAt ℝ ω (aug σ) z := by
  have h := chart_CD z hz
  have h₁ : ContDiffAt ℝ ω (fun a : Rows ι => moment σ a Prod.fst) (chart z.1 (xy z.2)) := by
    unfold moment det
    apply ContDiffAt.sum
    intro i _
    fun_prop
  have h₂ : ContDiffAt ℝ ω (fun a : Rows ι => moment σ a Prod.snd) (chart z.1 (xy z.2)) := by
    unfold moment det
    apply ContDiffAt.sum
    intro i _
    fun_prop
  unfold aug
  apply ContDiffAt.prodMk (by fun_prop)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · have he := h₁.comp (f := fun w : Space ι => chart w.1 (xy w.2)) z h
    exact he
  · have he := h₂.comp (f := fun w : Space ι => chart w.1 (xy w.2)) z h
    exact he

variable (F : Fan ι) (ho : (0 : Plane) ∈ interior F.body)
include ho

lemma gaps (x : Plane) :
    (∀ i, 0 < gap (facets F 0) i (xy x)) ↔ x ∈ interior F.body := by
  rw [F.interior_iff]
  apply forall_congr'
  intro i
  have he := normalizedGap F 0 x ho i
  rw [sub_zero] at he
  rw [he,lt_div_iff₀ ((F.interior_iff _).mp ho i),zero_mul]

lemma pairing_derivative (x v : Plane) (hx : x ∈ interior F.body) :
    HasDerivAt (fun t : ℝ => dot (moments (cyclic F) (facets F 0) (x+t • v)) v)
      (2 * ∑ i, F.curvature x v i) 0 := by
  have hp := (F.interior_iff x).mp hx
  have dc (i : ι) : HasDerivAt (fun t : ℝ => -F.correction (x+t • v) v i)
      (F.curvature x v i) 0 := by
    simp only [Fan.correction,F.affine_slack]
    exact Fan.curvature_calc _ _ _ _ _ (hp _) (hp _)
  have h : HasDerivAt (fun t : ℝ => ∑ i, -F.correction (x+t • v) v i)
      (∑ i, F.curvature x v i) 0 := HasDerivAt.fun_sum (fun i _ => dc i)
  apply (h.const_mul 2).congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (isOpen_interior.eventually_mem
    (by simpa using hx : x + (0:ℝ) • v ∈ interior F.body))] with t ht
  have he := normalizedChart F 0 (x+t • v) ho ht
  rw [sub_zero] at he
  change moment (cyclic F) (chart (facets F 0) (xy (x+t • v))) Prod.fst * v 0 +
    moment (cyclic F) (chart (facets F 0) (xy (x+t • v))) Prod.snd * v 1 =
    2 * ∑ i, -F.correction (x+t • v) v i
  rw [he, gradient F _ _ ht, Finset.sum_neg_distrib]
  ring

/-- The derivative with the parameters adjoined is invertible at every interior point. -/
theorem nonsingular (x : Plane) (hx : x ∈ interior F.body) :
    ∃ e : Space ι ≃L[ℝ] Space ι,
      HasFDerivAt (aug (cyclic F)) (e : Space ι →L[ℝ] Space ι) (facets F 0,x) := by
  let G := aug (cyclic F)
  let z : Space ι := (facets F 0,x)
  have hc : ContDiffAt ℝ ω G z := aug_CD _ z ((gaps F ho x).mpr hx)
  let D := fderiv ℝ G z
  have hd : HasFDerivAt G D z := (hc.differentiableAt (by simp)).hasFDerivAt
  have kernel (v : Space ι) (hv : D v = 0) : v = 0 := by
    have hp : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
    have hg : HasDerivAt (fun t : ℝ => G (z+t • v)) 0 0 := by
      have he : HasFDerivAt G D (z+(0:ℝ) • v) := by simpa using hd
      simpa only [Function.comp_def,hv] using he.comp_hasDerivAt 0 hp
    have hh (k : Space ι → ℝ) (hk : Differentiable ℝ k) :
        HasDerivAt (fun t : ℝ => k (G (z+t • v))) 0 0 := by
      simpa only [Function.comp_def,map_zero] using
        (hk (G (z+(0:ℝ) • v))).hasFDerivAt.comp_hasDerivAt 0 hg
    have hv₁ : v.1 = 0 := by
      have hfst : Differentiable ℝ (fun w : Space ι => w.1) := by fun_prop
      have hf := (hfst (G (z+(0:ℝ) • v))).hasFDerivAt.comp_hasDerivAt 0 hg
      have hf₀ : HasDerivAt (fun t : ℝ => z.1 + t • v.1) 0 0 := by
        rw [map_zero] at hf
        exact hf
      have hf₁ : HasDerivAt (fun t : ℝ => z.1 + t • v.1) v.1 0 := by
        simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v.1).const_add z.1
      exact hf₁.unique hf₀
    refine Prod.ext hv₁ ?_
    change v.2 = 0
    by_contra hv₂
    have he := hh (fun w => dot w.2 v.2) (by unfold dot; fun_prop)
    change HasDerivAt (fun t : ℝ =>
      dot (moments (cyclic F) (facets F 0+t • v.1) (x+t • v.2)) v.2) 0 0 at he
    simp only [hv₁,smul_zero,add_zero] at he
    exact (mul_pos (by norm_num : (0:ℝ) < 2) (F.hessian_positive x v.2 hx hv₂).1).ne'
      ((pairing_derivative F ho x v.2 hx).unique he)
  have hinj : Function.Injective D.toLinearMap := by
    intro u v huv
    exact sub_eq_zero.mp (kernel (u-v) (by rw [map_sub,sub_eq_zero]; exact huv))
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, hd⟩

def solves (a : Rows ι) (x : Plane) : Prop :=
  (∀ i, 0 < gap a i (xy x)) ∧ moments σ a x = 0

/-- The critical branch on strict rows. Its extension away from the chamber is immaterial. -/
def minimizer (a : Rows ι) : Plane := by
  classical
  exact if h : ∃ x, solves σ a x then h.choose else 0

def minimalValue (a : Rows ι) : ℝ :=
  twiceArea σ (chart a (xy (minimizer σ a))) / 2

theorem solves_iff (x : Plane) :
    solves (cyclic F) (facets F 0) x ↔
      x ∈ interior F.body ∧ IsMinOn F.polarArea (interior F.body) x := by
  unfold solves
  rw [gaps F ho]
  apply and_congr_right
  intro hx
  have he := normalizedChart F 0 x ho hx
  rw [sub_zero] at he
  rw [stationary_iff_minimum F _ hx]
  unfold moments
  rw [he]
  exact ⟨fun h => ⟨congrFun h 0,congrFun h 1⟩, fun h => plane_ext h.1 h.2⟩

theorem unique_solution : ∃! x, solves (cyclic F) (facets F 0) x := by
  simp_rw [solves_iff F ho]
  exact F.uniqueMinimum ⟨0,ho⟩

omit ho [Nonempty ι] in
theorem minimizer_solves {a : Rows ι} (h : ∃ x, solves σ a x) :
    solves σ a (minimizer σ a) := by
  classical
  rw [minimizer,dite_eq_left h]
  exact h.choose_spec

/-- The analytic formulas select precisely the minimizer and polar area of the given fan. -/
theorem minimizer_correct :
    let x := minimizer (cyclic F) (facets F 0)
    x ∈ interior F.body ∧ IsMinOn F.polarArea (interior F.body) x ∧
      minimalValue (cyclic F) (facets F 0) = F.polarArea x := by
  let x := minimizer (cyclic F) (facets F 0)
  have hm := (solves_iff F ho x).mp (minimizer_solves _ (unique_solution F ho).exists)
  refine ⟨hm.1,hm.2,?_⟩
  have he := normalizedChart F 0 x ho hm.1
  rw [sub_zero] at he
  unfold minimalValue
  rw [he,area_eq F _ hm.1]
  ring

omit ho in
theorem strict_unique (h₁ : ∀ i, σ i ≠ i) (h₂ : ∀ i, σ (σ i) ≠ i)
    (a : Rows ι) (ha : a ∈ strictRows σ) : ∃! x, solves σ a x := by
  obtain ⟨F,hσ,ho,he⟩ := fan_of_facets σ a h₁ h₂ ha.1 ha.2
  rw [← hσ,← he]
  exact unique_solution F ho

omit ho [Fintype ι] [Nonempty ι] in
lemma continuous_gaps (a : Rows ι) (f : Rows ι → Plane) (hf : ContinuousAt f a) (i : ι) :
    ContinuousAt (fun b => gap b i (xy (f b))) a := by
  have cw : Continuous (fun w : Space ι => gap w.1 i (xy w.2)) := by
    unfold gap paired xy
    fun_prop
  have cs : ContinuousAt (fun b => (b,f b)) a := continuousAt_id.prodMk hf
  have he := cw.continuousAt (x := (a,f a)) |>.comp (f := fun b => (b,f b)) cs
  exact he

omit ho in
theorem minimizer_CD (h₁ : ∀ i, σ i ≠ i) (h₂ : ∀ i, σ (σ i) ≠ i)
    (a : Rows ι) (ha : a ∈ strictRows σ) : ContDiffAt ℝ ω (minimizer σ) a := by
  let x := minimizer σ a
  have hs : solves σ a x := minimizer_solves σ (strict_unique σ h₁ h₂ a ha).exists
  let z : Space ι := (a,x)
  have hc : ContDiffAt ℝ ω (aug σ) z := aug_CD σ z hs.1
  have hn : ∃ e : Space ι ≃L[ℝ] Space ι, HasFDerivAt (aug σ) (e : Space ι →L[ℝ] Space ι) z := by
    obtain ⟨G,hσ,h₀,he⟩ := fan_of_facets σ a h₁ h₂ ha.1 ha.2
    have hx := hs.1
    rw [← he] at hx
    unfold z
    rw [← he,← hσ]
    exact nonsingular G h₀ x ((gaps G h₀ x).mp hx)
  obtain ⟨e,hd⟩ := hn
  have hw : (ω : ℕ∞ω) ≠ 0 := by simp
  let g := hc.localInverse hd hw
  let j : Rows ι → Space ι := fun b => (b,0)
  have h₀ : aug σ z = j a := Prod.ext rfl hs.2
  have hg : ContDiffAt ℝ ω g (j a) := h₀ ▸ hc.to_localInverse hd hw
  have hj : ContDiffAt ℝ ω j a := by unfold j; fun_prop
  have hb : ContDiffAt ℝ ω (g ∘ j) a := hg.comp a hj
  have hsmooth : ContDiffAt ℝ ω (fun b => (g (j b)).2) a := hb.snd
  apply hsmooth.congr_of_eventuallyEq
  have he := hc.hasStrictFDerivAt hd hw
  have hga : g (j a) = z := by
    rw [← h₀]
    exact he.eventually_left_inverse.self_of_nhds
  have hgaps : ∀ᶠ b in 𝓝 a, ∀ i, 0 < gap b i (xy (g (j b)).2) := by
    refine eventually_all.mpr (fun i => ?_)
    have c := continuous_gaps a (fun b => (g (j b)).2) hsmooth.continuousAt i
    apply c.eventually (lt_mem_nhds _)
    dsimp only
    rw [hga]
    exact hs.1 i
  have hright : ∀ᶠ w in 𝓝 (j a), aug σ (g w) = w := by
    rw [← h₀]
    exact he.eventually_right_inverse
  filter_upwards [hj.continuousAt.eventually hright,hgaps,(strict_open σ).eventually_mem ha]
    with b hgb hp hst
  have hfst : (g (j b)).1 = b := congrArg Prod.fst hgb
  have hsnd : moments σ (g (j b)).1 (g (j b)).2 = 0 := congrArg Prod.snd hgb
  rw [hfst] at hsnd
  have hu := strict_unique σ h₁ h₂ b hst
  exact hu.unique (minimizer_solves σ hu.exists) ⟨hp,hsnd⟩

omit ho [Fintype ι] [Nonempty ι] in
theorem strict_cycles (a : Rows ι) (ha : a ∈ strictRows σ) :
    (∀ i, σ i ≠ i) ∧ (∀ i, σ (σ i) ≠ i) := by
  constructor
  · intro i hi
    have h := ha.1 i
    rw [hi] at h
    unfold det at h
    nlinarith
  · intro i hi
    have h := ha.1 i
    have k := ha.1 (σ i)
    rw [hi] at k
    unfold det at h k
    nlinarith

omit ho in
/-- Real-analytic dependence of the unique minimizing point and its true polar
area on every strict tuple of normalized facet rows. -/
theorem analytic_minimum (a : Rows ι) (ha : a ∈ strictRows σ) :
    AnalyticAt ℝ (minimizer σ) a ∧ AnalyticAt ℝ (minimalValue σ) a := by
  obtain ⟨h₁,h₂⟩ := strict_cycles σ a ha
  have hm := minimizer_CD σ h₁ h₂ a ha
  refine ⟨hm.analyticAt,ContDiffAt.analyticAt ?_⟩
  let p : Rows ι → Space ι := fun b => (b,minimizer σ b)
  have hp : ContDiffAt ℝ ω p a := ContDiffAt.prodMk (by fun_prop) hm
  have hs := minimizer_solves σ (strict_unique σ h₁ h₂ a ha).exists
  have hc := (chart_CD (p a) hs.1).comp (f := p) a hp
  have hA : ContDiffAt ℝ ω (fun b : Rows ι => twiceArea σ b / 2)
      (chart a (xy (minimizer σ a))) := by
    unfold twiceArea det
    simp only [div_eq_mul_inv]
    apply ContDiffAt.mul _ (by fun_prop)
    apply ContDiffAt.sum
    intro i _
    fun_prop
  have he := hA.comp (f := fun b => chart b (xy (minimizer σ b))) a hc
  exact he

end PolarVolumes.Special
end