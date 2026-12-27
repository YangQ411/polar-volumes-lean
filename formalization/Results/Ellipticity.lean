import Results.LabelBoundary
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace PolarVolumes.Transverse
open Area ConeHessian Set Filter Topology
open scoped ContDiff

def cotL : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := cot
    map_add' := by intro x y; ext d; simp [cot_apply,dot]; ring
    map_smul' := by intro a x; ext d; simp [cot_apply,dot]; ring }

theorem elliptic_ne (L : Plane →L[ℝ] Plane) (hp : 0 < L.det)
    (hs : ∀ v w, dot (L v) w = dot (L w) v) (d : Plane) (hd : d ≠ 0) :
    dot (L d) d ≠ 0 := by
  let e : Plane := Pi.single 0 1
  let f : Plane := Pi.single 1 1
  have h : 0 < L e 0 * L f 1 - L f 0 * L e 1 := by
    have ht : 0 < (LinearMap.toMatrix' L.toLinearMap).det := by
      rw [LinearMap.det_toMatrix']; exact hp
    simp only [Matrix.det_fin_two, LinearMap.toMatrix'_apply] at ht
    exact ht
  have b : L e 1 = L f 0 := by simpa [dot,e,f,Pi.single_apply] using hs e f
  rw [b] at h
  have t : L d = d 0 • L e + d 1 • L f := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    exact plane_ext (by simp [e,f]) (by simp [e,f])
  intro hn
  simp only [dot,t,Pi.add_apply,Pi.smul_apply,smul_eq_mul,b] at hn
  have d1 : d 1 = 0 := by
    by_contra ne
    nlinarith only [mul_pos h (sq_pos_of_ne_zero ne),sq_nonneg (L e 0*d 0+L f 0*d 1),
      congrArg (fun x => L e 0*x) hn]
  rw [d1] at hn
  have d0 : d 0 ≠ 0 := fun hz => hd (plane_ext hz d1)
  have a : L e 0 ≠ 0 := by intro ha; rw [ha] at h; nlinarith [sq_nonneg (L f 0)]
  simp [a,d0] at hn

theorem elliptic_positive {K : Set Plane} (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (0:Plane) ∈ interior K) (u : Plane → ℝ) (g : Plane → Plane)
    (hu : ContinuousOn u K)
    (hs : ∀ y ∈ K, y ∉ interior K →
      Tendsto (fun t : ℝ => (u ((1-t) • y) - u y)/t) (𝓝[>] 0) atBot)
    (hg : ∀ y ∈ interior K, HasFDerivAt u (cot (g y)) y)
    (hr : ∀ y ∈ interior K, ContDiffAt ℝ ∞ g y)
    (hp : ∀ y ∈ interior K, 0 < (fderiv ℝ g y).det)
    (x : Plane) (hx : x ∈ interior K) (d : Plane) (hd : d ≠ 0) :
    0 < dot (fderiv ℝ g x d) d := by
  let A := fun y => dot (fderiv ℝ g y d) d
  have hn (y) (hy : y ∈ interior K) : A y ≠ 0 := by
    refine elliptic_ne _ (hp y hy) ?_ d hd
    have h : ∀ᶠ z in 𝓝 y, HasFDerivAt u ((cotL ∘ g) z) z := by
      filter_upwards [isOpen_interior.eventually_mem hy] with z hz using hg z hz
    exact second_derivative_symmetric_of_eventually_of_real h
      (cotL.hasFDerivAt.comp y ((hr y hy).differentiableAt (by simp)).hasFDerivAt)
  have ha : ContinuousOn A (interior K) := by
    have c : ContinuousOn (fderiv ℝ g) (interior K) := fun y hy =>
      ((hr y hy).continuousAt_fderiv (by simp)).continuousWithinAt
    exact (continuousOn_const (c := cotL)).clm_apply (c.clm_apply (continuousOn_const (c := d))) |>.clm_apply (continuousOn_const (c := d))
  obtain ⟨y,hy,hm⟩ := hk.exists_isMinOn ⟨0,interior_subset hi⟩ hu
  have hiy : y ∈ interior K := by
    by_contra ne
    have h := (hs y hy ne).eventually (eventually_lt_atBot 0)
    obtain ⟨t,ht,ht0,ht1⟩ := (h.and ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds))).exists
    have hK : (1-t) • y ∈ K := by
      simpa using hc hy (interior_subset hi) (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr (hm hK)) ht0.le)) ht
  by_contra! h
  have neg : A y < 0 := by
    by_contra! hn'
    obtain ⟨w,hw,he⟩ := hc.interior.isPreconnected.intermediate_value hx hiy ha (show (0:ℝ) ∈ Icc (A x) (A y) from ⟨h,hn'⟩)
    exact hn w hw he
  let l := fun t : ℝ => y + t • d
  let F := fun t => u (l t)
  let G := fun t => dot (g (l t)) d
  have dl (t : ℝ) : HasDerivAt l d t := by
    simpa only [one_smul,l] using ((hasDerivAt_id' t).smul_const d).const_add y
  have df (t) (ht : l t ∈ interior K) : HasDerivAt F (G t) t :=
    (hg _ ht).comp_hasDerivAt t (dl t)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), l t ∈ interior K :=
    (dl 0).continuousAt.eventually (isOpen_interior.eventually_mem (by simpa [l] using hiy))
  have hf : IsLocalMin F 0 := by
    filter_upwards [he] with t ht
    simpa [F,l] using hm (interior_subset ht)
  have z : G 0 = 0 := hf.hasDerivAt_eq_zero (df 0 he.self_of_nhds)
  have dg : HasDerivAt G (A y) 0 := by
    have p := ((hr y hiy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (dl 0) (by simp [l])
    simpa [G,A,Function.comp_def,cot_apply,dot,mul_comm] using (cot d).hasFDerivAt.comp_hasDerivAt 0 p
  have nb : ∀ᶠ t in 𝓝[>] (0:ℝ), G t < 0 := by
    filter_upwards [(dg.tendsto_slope_zero.eventually (gt_mem_nhds neg)).filter_mono
      (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin] with t ht ht0
    have ht0' : 0 < t := ht0
    simp only [zero_add,z,sub_zero,smul_eq_mul] at ht
    exact neg_of_mul_neg_right ht (inv_nonneg.mpr ht0'.le)
  obtain ⟨a,ha',hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (nb.and (he.filter_mono nhdsWithin_le_nhds))
  have hI (t) (ht : t ∈ Icc 0 a) : l t ∈ interior K := by
    rcases ht.1.eq_or_lt with rfl|h'
    · exact he.self_of_nhds
    exact (hb ⟨h',ht.2⟩).2
  have mf := strictAntiOn_of_deriv_neg (convex_Icc (0:ℝ) a)
    (show ContinuousOn F (Icc 0 a) from fun t ht => (df t (hI t ht)).continuousAt.continuousWithinAt)
    (by
      intro t ht
      rw [(df t (hI t (interior_subset ht))).deriv]
      rw [interior_Icc] at ht
      exact (hb ⟨ht.1,ht.2.le⟩).1)
  have lt := mf (left_mem_Icc.mpr ha'.le) (right_mem_Icc.mpr ha'.le) ha'
  exact lt.not_ge (by simpa [F,l] using hm (interior_subset (hI a (right_mem_Icc.mpr ha'.le))))

#print axioms elliptic_positive
namespace Label
open GoodCone
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- No curvature assumption is needed for the logarithmic boundary problem. -/
def correct (v : ι → Vec) (F : Fan ι)
    (h₁ : ∀ i, (v i).2.2 = 1) (hh : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
    (z : Plane) (hz : z ∈ interior F.body)
    (h : Plane → ℝ) (g : Plane → Plane)
    (reg : ∀ y ∈ body v z, DifferentiableAt ℝ h y)
    (deriv : ∀ y ∈ interior (body v z),
      HasFDerivAt (fun x => entropy v z x + h x) (cot (g y)) y)
    (smooth : ∀ y ∈ interior (body v z), ContDiffAt ℝ ∞ g y)
    (det : ∀ y ∈ interior (body v z),
      (fderiv ℝ g y).det = Real.exp (dot (g y) y - (entropy v z y + h y))) :
    Correction v z where
  h := h
  g := g
  reg := reg
  deriv := deriv
  smooth := smooth
  pos := elliptic_positive (compact F v hh z hz) (convex F v hh z)
    (zero_interior F v hh z) _ g
    ((continuous v z).continuousOn.add (fun y hy =>
      (reg y hy).continuousAt.continuousWithinAt))
    (fun y hy hn => slope v h₁ z h y (zero_label v F hh z y hy hn) (reg y hy))
    deriv smooth (fun y hy => by rw [det y hy]; exact Real.exp_pos _)
  det := det

#print axioms correct
end Label
end PolarVolumes.Transverse
