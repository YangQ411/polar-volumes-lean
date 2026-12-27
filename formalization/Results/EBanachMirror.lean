import Results.EBanachSeries

noncomputable section
namespace PolarVolumes.LocalLift.Seeley
open Filter Set Axis
open scoped ContDiff Topology
set_option maxHeartbeats 1600000

structure DilationRule where
  b : Node → ℝ
  c : Node → ℝ
  neg : ∀ j, b j ≤ -1
  absSum : ∀ k : ℕ, Summable fun j => |c j * b j ^ k|
  moment : ∀ k : ℕ, ∑' j, c j * b j ^ k = 1

def scale (b : ℝ) : XY →L[ℝ] XY :=
  (b • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem scale_bounds {b : ℝ} (hb : b ≤ -1) :
    ‖scale b‖ ≤ |b| ∧ ∀ x : XY, ‖x‖ ≤ ‖scale b x‖ := by
  have he : 1 ≤ |b| := le_trans (by linarith) (neg_le_abs _)
  have hl (x : ℝ) : ‖x‖ ≤ |b| * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) he
  have eq (x : XY) : ‖scale b x‖ = max (|b| * ‖x.1‖) ‖x.2‖ := by
    change ‖(b * x.1,x.2)‖ = _
    rw [Prod.norm_def,norm_mul, Real.norm_eq_abs b]
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro x
    rw [eq,Prod.norm_def]
    exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
      ((hl x.2).trans <| mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))
  · intro x
    rw [eq,Prod.norm_def]
    exact max_le_max (hl x.1) le_rfl

abbrev right (s : Set ℝ) : Set XY := Ici (0:ℝ) ×ˢ s
abbrev left (s : Set ℝ) : Set XY := Iic (0:ℝ) ×ˢ s
abbrev whole (s : Set ℝ) : Set XY := (univ:Set ℝ) ×ˢ s

def part (f : XY → ℝ) (s : Set ℝ) (v : XY) (x : XY) := fderivWithin ℝ f (right s) x v

namespace DilationRule
variable (W : DilationRule)

def coeff (k : ℕ) (i : Node) := W.c i * W.b i ^ k

def mirror (k : ℕ) (f : XY → ℝ) (x : XY) :=
  ∑' i, W.coeff k i * f (scale (W.b i) x)

def derivTerm (k : ℕ) (f : XY → ℝ) (s : Set ℝ) (i : Node) (x : XY) : XY →L[ℝ] ℝ :=
  W.coeff k i • (fderivWithin ℝ f (right s) (scale (W.b i) x)).comp (scale (W.b i))

theorem scale_maps (s : Set ℝ) (i : Node) : MapsTo (scale (W.b i)) (left s) (right s) :=
  fun _ hx => ⟨mul_nonneg_of_nonpos_of_nonpos ((W.neg i).trans (by norm_num)) hx.1,hx.2⟩

theorem deriv_bound (k : ℕ) (s : Set ℝ) {f : XY → ℝ}
    {M : ℝ} (hM : ∀ y ∈ right s, ‖fderivWithin ℝ f (right s) y‖ ≤ M)
    (i : Node) (x : XY) (hx : x ∈ left s) :
    ‖W.derivTerm k f s i x‖ ≤ |W.coeff (k+1) i| * M := by
  rw [derivTerm, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)).trans ?_
  have hh := mul_le_mul (hM _ (W.scale_maps s i hx)) (scale_bounds (W.neg i)).1
    (norm_nonneg _) ((norm_nonneg _).trans (hM _ (W.scale_maps s i hx)))
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg (W.coeff k i))).trans ?_
  rw [show W.coeff (k+1) i = W.coeff k i * W.b i by simp [coeff,pow_succ,mul_assoc], abs_mul]
  exact le_of_eq (by ring)

theorem mirror_deriv (k : ℕ) {U s : Set ℝ} (hu : IsOpen U) (hc : Convex ℝ U) (hs : closure U = s)
    (hd : UniqueDiffOn ℝ (right s)) {f : XY → ℝ}
    (hf : ContDiffOn ℝ ∞ f (right s)) (h0 : vanishes (right s) f)
    {x : XY} (hx : x ∈ left s) :
    HasFDerivWithinAt (W.mirror k f) (∑' i, W.derivTerm k f s i x) (left s) x ∧
    Summable (fun i => W.derivTerm k f s i x) := by
  have hs' : IsClosed (right s) := isClosed_Ici.prod (hs ▸ isClosed_closure)
  have hf' : ContinuousOn (fderivWithin ℝ f (right s)) (right s) :=
    (hf.fderivWithin hd (m:=∞) (by simp)).continuousOn
  obtain ⟨R,_,hR⟩ := h0.bound hs' hf.continuousOn
  obtain ⟨M,_,hM⟩ := h0.deriv.bound hs' hf'
  have hB := W.deriv_bound k s hM
  refine ⟨?_,Summable.of_norm_bounded ((W.absSum (k+1)).mul_right M) (fun i => hB i x hx)⟩
  apply series_deriv (isOpen_Iio.prod hu) ((convex_Iio (0:ℝ)).prod hc)
    (by simp [closure_prod_eq,hs,left])
    (fun i y => W.coeff k i * f (scale (W.b i) y)) (W.derivTerm k f s)
    ((W.absSum k).mul_right R) ((W.absSum (k+1)).mul_right M) _ _ _ hB hx
  · intro i y hy
    exact (((hf.differentiableOn (by simp)) _ (W.scale_maps s i hy)).hasFDerivWithinAt.comp y
      (scale (W.b i)).hasFDerivAt.hasFDerivWithinAt (W.scale_maps s i)).const_smul (W.coeff k i)
  · intro i
    exact (continuousOn_const (c:=W.coeff k i)).smul
      ((hf'.comp (scale (W.b i)).continuous.continuousOn (W.scale_maps s i)).clm_comp (continuousOn_const (c:=scale (W.b i))))
  · intro i y hy
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hR _ (W.scale_maps s i hy)) (abs_nonneg _)

#print axioms mirror_deriv
end DilationRule
end PolarVolumes.LocalLift.Seeley
