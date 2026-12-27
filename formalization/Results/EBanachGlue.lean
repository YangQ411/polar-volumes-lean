import Results.EBanachMirror

noncomputable section
namespace PolarVolumes.LocalLift.Seeley
open Filter Set Axis
open scoped ContDiff Topology
set_option maxHeartbeats 1550000

def combine (a b : ℝ) : XY →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem eq_combine (A : XY →L[ℝ] ℝ) (a b : ℝ)
    (ha : A (1,0) = a) (hb : A (0,1) = b) : A = combine a b := by
  apply ContinuousLinearMap.ext
  intro x
  have h : x = x.1 • ((1,0):XY) + x.2 • ((0,1):XY) := by ext <;> simp
  nth_rw 1 [h]
  rw [map_add,map_smul,map_smul,ha,hb]
  simp [combine,mul_comm]

namespace DilationRule
variable (W : DilationRule)

def extend (k : ℕ) (f : XY → ℝ) (x : XY) :=
  if 0 ≤ x.1 then f x else W.mirror k f x

theorem extend_right (k : ℕ) (f : XY → ℝ) (s : Set ℝ) : EqOn (W.extend k f) f (right s) :=
  fun x h => by simp [extend, show 0 ≤ x.1 from h.1]

theorem extend_left (k : ℕ) (f : XY → ℝ) (s : Set ℝ) :
    EqOn (W.extend k f) (W.mirror k f) (left s) := by
  intro x hx
  rcases lt_or_eq_of_le (show x.1 ≤ 0 from hx.1) with h|h
  · simp [extend,h.not_ge]
  · have he (i : Node) : scale (W.b i) x = x := by
      change (W.b i * x.1,x.2) = x
      ext <;> simp [h]
    simp_rw [extend,show 0 ≤ x.1 from h.ge,ite_true,mirror,he,tsum_mul_right,
      coeff,W.moment,one_mul]

theorem deriv_coordinates (k : ℕ) (f : XY → ℝ) (s : Set ℝ) (x : XY)
    (hsum : Summable (fun i => W.derivTerm k f s i x)) :
    (∑' i, W.derivTerm k f s i x) =
      combine (W.mirror (k+1) (part f s (1,0)) x) (W.mirror k (part f s (0,1)) x) := by
  apply eq_combine
  · change ContinuousLinearMap.apply ℝ ℝ ((1,0):XY) (∑' i, W.derivTerm k f s i x) = _
    rw [ContinuousLinearMap.map_tsum _ hsum]
    apply tsum_congr
    intro i
    have he : scale (W.b i) (1,0) = W.b i • ((1,0):XY) := by
      change (W.b i * 1,0) = _
      ext <;> simp
    simp only [ContinuousLinearMap.apply_apply,derivTerm,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,he,map_smul,smul_eq_mul,part,coeff,pow_succ]
    ring
  · change ContinuousLinearMap.apply ℝ ℝ ((0,1):XY) (∑' i, W.derivTerm k f s i x) = _
    rw [ContinuousLinearMap.map_tsum _ hsum]
    apply tsum_congr
    intro i
    have he : scale (W.b i) (0,1) = (0,1) := by
      change (W.b i * 0,1) = _
      simp
    simp only [ContinuousLinearMap.apply_apply,derivTerm,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,he,smul_eq_mul,part]

theorem extend_deriv (k : ℕ) {U s : Set ℝ} (hu : IsOpen U) (hc : Convex ℝ U) (hs : closure U = s)
    (hd : UniqueDiffOn ℝ (right s)) {f : XY → ℝ}
    (hf : ContDiffOn ℝ ∞ f (right s)) (h0 : vanishes (right s) f)
    (x : XY) :
    HasFDerivWithinAt (W.extend k f)
      (combine (W.extend (k+1) (part f s (1,0)) x) (W.extend k (part f s (0,1)) x))
      (whole s) x := by
  have hclosed : IsClosed s := hs ▸ isClosed_closure
  have hDom : whole s = right s ∪ left s := by
    ext a
    simp only [whole,right,left,mem_prod,mem_union,mem_univ,true_and,mem_Iic,mem_Ici]
    exact ⟨fun h => (le_total 0 a.1).imp (fun t => ⟨t,h⟩) (fun t => ⟨t,h⟩),
      fun h => h.elim And.right And.right⟩
  rw [hDom]
  apply HasFDerivWithinAt.union
  · by_cases hx : x ∈ right s
    · rw [W.extend_right _ _ _ hx,W.extend_right _ _ _ hx]
      exact (((hf.differentiableOn (by simp)) x hx).hasFDerivWithinAt.congr'
        (W.extend_right k f s) hx).congr_fderiv (eq_combine _ _ _ rfl rfl)
    · exact HasFDerivWithinAt.of_notMem_closure (by rw [(isClosed_Ici.prod hclosed).closure_eq]; exact hx)
  · by_cases hx : x ∈ left s
    · obtain ⟨hh,ht⟩ := W.mirror_deriv k hu hc hs hd hf h0 hx
      rw [W.extend_left _ _ _ hx,W.extend_left _ _ _ hx]
      exact (hh.congr' (W.extend_left k f s) hx).congr_fderiv (W.deriv_coordinates k f s x ht)
    · exact HasFDerivWithinAt.of_notMem_closure (by rw [(isClosed_Iic.prod hclosed).closure_eq]; exact hx)

#print axioms extend_deriv
end DilationRule
end PolarVolumes.LocalLift.Seeley
