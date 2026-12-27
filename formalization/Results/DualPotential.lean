import Results.SupportGrowth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace PolarVolumes.Transverse
open Area ConeHessian Set Filter Topology
open scoped ContDiff

def cot (x : Plane) : Plane →L[ℝ] ℝ :=
  x 0 • ContinuousLinearMap.proj 0 + x 1 • ContinuousLinearMap.proj 1

theorem cot_apply (x y : Plane) : cot x y = dot x y := rfl

/-- Normalized dual potential on a closed body. The boundary condition is local
along one inward direction and is proved below for logarithmic labels. -/
structure Dual (K : Set Plane) where
  compact : IsCompact K
  convex : Convex ℝ K
  inside : (0:Plane) ∈ interior K
  u : Plane → ℝ
  g : Plane → Plane
  cont : ContinuousOn u K
  slope : ∀ y ∈ K, y ∉ interior K →
    Tendsto (fun t : ℝ => (u ((1-t) • y) - u y)/t) (𝓝[>] 0) atBot
  grad : ∀ y ∈ interior K, HasFDerivAt u (cot (g y)) y
  smooth : ∀ y ∈ interior K, ContDiffAt ℝ ∞ g y
  positive : ∀ y ∈ interior K, ∀ d : Plane, d ≠ 0 → 0 < dot (fderiv ℝ g y d) d
  equation : ∀ y ∈ interior K, (fderiv ℝ g y).det = Real.exp (dot (g y) y - u y)

namespace Dual
variable {K : Set Plane} (U : Dual K)

lemma reaches (x : Plane) : ∃ y ∈ interior K, U.g y = x ∧
    ∀ w ∈ K, U.u y - dot x y ≤ U.u w - dot x w := by
  let f := fun y => U.u y - dot x y
  have cf : ContinuousOn f K := U.cont.sub (by unfold dot; fun_prop)
  obtain ⟨y,hy,hm⟩ := U.compact.exists_isMinOn ⟨0,interior_subset U.inside⟩ cf
  have hi : y ∈ interior K := by
    by_contra hn
    have hd := (U.slope y hy hn).eventually (eventually_lt_atBot (-dot x y))
    obtain ⟨t,ht,ht0,ht1⟩ := (hd.and ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds))).exists
    have hk : (1-t) • y ∈ K := by
      simpa using U.convex hy (interior_subset U.inside) (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have h : U.u y - dot x y ≤ U.u ((1-t) • y) - dot x ((1-t) • y) := hm hk
    rw [show dot x ((1-t) • y) = (1-t)*dot x y by simp [dot]; ring] at h
    linarith [(div_lt_iff₀ ht0).mp ht]
  have he (d : Plane) : dot (U.g y) d = dot x d := by
    have hc : Continuous (fun t : ℝ => y+t • d) := by fun_prop
    have hl : IsLocalMin (fun t : ℝ => f (y + t • d)) 0 := by
      filter_upwards [hc.continuousAt.eventually (isOpen_interior.eventually_mem
        (show y+(0:ℝ) • d ∈ interior K by simpa))] with t ht
      simpa using hm (interior_subset ht)
    have hd : HasDerivAt (fun t : ℝ => y + t • d) d 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add y
    have h := ((U.grad y hi).sub (cot x).hasFDerivAt).comp_hasDerivAt_of_eq 0 hd (by simp)
    exact sub_eq_zero.mp (hl.hasDerivAt_eq_zero h)
  refine ⟨y,hi,plane_ext ?_ ?_,fun _ hw => hm hw⟩
  · simpa [dot] using he ![1,0]
  · simpa [dot] using he ![0,1]

lemma inj : InjOn U.g (interior K) := by
  intro x hx y hy e
  by_contra hn
  let d := y-x
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  let f := fun t : ℝ => cot d (U.g (x+t • d))
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (cot d (fderiv ℝ U.g (x+t • d) d)) t := by
    have hi := U.convex.interior.add_smul_sub_mem hx hy ht
    have h := (U.smooth _ hi).differentiableAt (by simp)
    have h' : HasDerivAt (fun t : ℝ => x+t • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add x
    exact (cot d).hasFDerivAt.comp_hasDerivAt t (h.hasFDerivAt.comp_hasDerivAt t h')
  have hs : StrictMonoOn f (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (ha t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [(ha t (interior_subset ht)).deriv,cot_apply]
    have hp := U.positive _ (U.convex.interior.add_smul_sub_mem hx hy (interior_subset ht)) d hd
    simpa [d,dot,mul_comm] using hp
  have hlt := hs (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp [f,d,e] at hlt

def q (x : Plane) := (U.reaches x).choose
theorem mem (x : Plane) : U.q x ∈ interior K := (U.reaches x).choose_spec.1
theorem right (x : Plane) : U.g (U.q x) = x := (U.reaches x).choose_spec.2.1
theorem left (y : Plane) (hy : y ∈ interior K) : U.q (U.g y) = y :=
  U.inj (U.mem _) hy (U.right _)

theorem image : range U.q = interior K := by
  exact Subset.antisymm (range_subset_iff.mpr U.mem) (fun y h => ⟨U.g y,U.left y h⟩)

theorem equivalence (x : Plane) :
    ∃ e : Plane ≃L[ℝ] Plane, e.toContinuousLinearMap = fderiv ℝ U.g (U.q x) := by
  let A := (fderiv ℝ U.g (U.q x)).toLinearMap
  have hin : Function.Injective A := by
    intro a b h
    by_contra hn
    have hp := U.positive _ (U.mem x) (a-b) (sub_ne_zero.mpr hn)
    change 0 < dot (A (a-b)) _ at hp
    simp [map_sub,h,dot] at hp
  have sur := (LinearMap.injective_iff_surjective (f := A)).mp hin
  exact ⟨(LinearEquiv.ofBijective A ⟨hin,sur⟩).toContinuousLinearEquiv,rfl⟩

theorem inverse_derivative (x : Plane) (e : Plane ≃L[ℝ] Plane)
    (he : e.toContinuousLinearMap = fderiv ℝ U.g (U.q x)) :
    HasFDerivAt U.q e.symm.toContinuousLinearMap x := by
  have h : HasStrictFDerivAt U.g e.toContinuousLinearMap (U.q x) := by
    rw [he]
    have hc := U.smooth _ (U.mem x)
    exact hc.hasStrictFDerivAt (hc.differentiableAt (by simp)).hasFDerivAt (by simp)
  have eq := h.localInverse_unique (g := U.q) (by
    filter_upwards [isOpen_interior.mem_nhds (U.mem x)] with y hy
    exact U.left y hy)
  have hi := h.to_localInverse.hasFDerivAt
  rw [U.right] at eq hi
  exact hi.congr_of_eventuallyEq eq


def ψ (x : Plane) := dot x (U.q x) - U.u (U.q x)

theorem differentiable_q : Differentiable ℝ U.q := by
  intro x
  obtain ⟨e,he⟩ := U.equivalence x
  exact (U.inverse_derivative x e he).differentiableAt

theorem differentiable : Differentiable ℝ U.ψ := by
  intro x
  have h := U.differentiable_q
  exact (show DifferentiableAt ℝ (fun x => dot x (U.q x)) x by unfold dot; fun_prop).sub
    ((U.grad _ (U.mem x)).differentiableAt.comp x (h x))

def H (x : Plane) : Mat := LinearMap.toMatrix' (fderiv ℝ U.q x).toLinearMap

lemma apply_H (x d : Plane) : step (U.H x) d = fderiv ℝ U.q x d := by
  let M := (fderiv ℝ U.q x).toLinearMap
  have he : (LinearMap.toMatrix' M).mulVec d = M d := LinearMap.toMatrix'_mulVec _ _
  rw [show fderiv ℝ U.q x d = M d from rfl,← he]
  funext i
  simp [step,dot,H,M,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

theorem second : SecondOrder U.ψ U.q U.H := by
  have qd (x d : Plane) : HasDerivAt (fun t : ℝ => U.q (x + t • d)) (fderiv ℝ U.q x d) 0 := by
    have hd : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
    exact (U.differentiable_q x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  constructor
  · intro x d
    have md := qd x d
    have hd := (U.grad _ (U.mem x)).comp_hasDerivAt_of_eq 0 md (by simp)
    rw [U.right] at hd
    have hi (i : Fin 2) : HasDerivAt (fun t : ℝ => (x+t • d) i) (d i) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (d i)).const_add (x i))
    have hp := (((hi 0).mul (hasDerivAt_pi.mp md 0)).add
      ((hi 1).mul (hasDerivAt_pi.mp md 1))).sub hd
    convert hp using 1
    all_goals try rfl
    simp [cot_apply,dot]
    ring
  · intro x d i
    rw [U.apply_H]
    exact hasDerivAt_pi.mp (qd x d) i

theorem positive_H (x d : Plane) (hd : d ≠ 0) : 0 < dot (step (U.H x) d) d := by
  obtain ⟨e,he⟩ := U.equivalence x
  have hn : e.symm d ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hd
  have hp := U.positive _ (U.mem x) _ hn
  rw [← he] at hp
  rw [U.apply_H,(U.inverse_derivative x e he).fderiv]
  simpa [dot,mul_comm] using hp

theorem equation_H (x : Plane) : (U.H x).det = Real.exp (-U.ψ x) := by
  obtain ⟨e,he⟩ := U.equivalence x
  rw [H, LinearMap.det_toMatrix',(U.inverse_derivative x e he).fderiv]
  change e.symm.toContinuousLinearMap.det = _
  rw [ContinuousLinearEquiv.det_coe_symm,he,U.equation _ (U.mem x),U.right,ψ,Real.exp_neg]

theorem growth : Growth K U.ψ := by
  obtain ⟨M,hM⟩ := U.compact.exists_bound_of_continuousOn U.cont
  constructor
  · refine ⟨M,fun x y hy => ?_⟩
    have hm : U.u (U.q x) - dot x (U.q x) ≤ U.u y - dot x y :=
      (U.reaches x).choose_spec.2.2 y hy
    have h := (abs_le.mp (show |U.u y| ≤ M from hM y hy)).2
    rw [ψ,show dot y x = dot x y by simp [dot,mul_comm]]
    linarith
  · refine ⟨M,fun x => ⟨U.q x,interior_subset (U.mem x),?_⟩⟩
    have h := (abs_le.mp (show |U.u (U.q x)| ≤ M from hM _ (interior_subset (U.mem x)))).1
    rw [ψ,show dot (U.q x) x = dot x (U.q x) by simp [dot,mul_comm]]
    linarith

def solution : Solution (interior K) where
  ψ := U.ψ
  q := U.q
  H := U.H
  differentiable := U.differentiable
  differentiable_q := U.differentiable_q
  second := U.second
  positive := U.positive_H
  equation := U.equation_H
  target := U.image

#print axioms solution
#print axioms growth
end Dual
end PolarVolumes.Transverse
