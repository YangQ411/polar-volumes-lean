import Results.HomogeneousCorrection
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Matrix RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 7000
variable {V : Set Z} {χ : Z → ℝ}

open BoundedContinuousFunction
variable {U K : Set Z} {F : Z × Z → ℝ}

def pack (g : Z → ℝ) : Z →ᵇ ℝ := by
  classical
  exact if h : ∃ w : Z →ᵇ ℝ, ⇑w = g then h.choose else 0

lemma pack_eq {g : Z → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) : ⇑(pack g) = g := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hg
  have hex : ∃ w : Z →ᵇ ℝ, ⇑w = g := by
    refine ⟨BoundedContinuousFunction.mkOfBound ⟨g,hg⟩ (M+M) ?_,rfl⟩
    intro x y
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hM x) (hM y))
  unfold pack
  rw [dite_eq_left hex]
  exact hex.choose_spec

def Slice (F : Z × Z → ℝ) (h : Z) := pack (fun z => F (h,z))

structure CompactSmooth (U K : Set Z) (F : Z × Z → ℝ) : Prop where
  op : IsOpen U
  compact : IsCompact K
  smooth : ∀ p : Z × Z, p.1 ∈ U → ContDiffAt ℝ ∞ F p
  outside : ∀ h ∈ U, ∀ z ∉ K, F (h,z) = 0

def dSlice (F : Z × Z → ℝ) (p : Z × Z) :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ Z Z)

namespace CompactSmooth
variable (H : CompactSmooth U K F)

include H in
lemma eval {h : Z} (hh : h ∈ U) (z : Z) : Slice F h z = F (h,z) := by
  have hc : Continuous (fun z => F (h,z)) :=
    continuous_iff_continuousAt.mpr fun z => (H.smooth (h,z) hh).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have hs : HasCompactSupport (fun z => F (h,z)) := by
    apply H.compact.of_isClosed_subset (isClosed_tsupport _)
    exact closure_minimal (fun y hy => by by_contra hn; exact hy (H.outside h hh y hn))
      H.compact.isClosed
  exact congrFun (pack_eq hc hs) z

include H in
lemma diff {h : Z} (hh : h ∈ U) (z : Z) :
    HasFDerivAt (fun t => F (t,z)) (dSlice F (h,z)) h := by
  have hp : HasFDerivAt (fun t => (t,z)) (ContinuousLinearMap.inl ℝ Z Z) h :=
    (hasFDerivAt_id h).prodMk (hasFDerivAt_const z h)
  exact ((H.smooth (h,z) hh).differentiableAt (by simp)).hasFDerivAt.comp h hp

include H in
lemma diff_outside {h : Z} (hh : h ∈ U) {z : Z} (hz : z ∉ K) : dSlice F (h,z) = 0 := by
  have he : (fun t => F (t,z)) =ᶠ[𝓝 h] fun _ => 0 := by
    filter_upwards [H.op.mem_nhds hh] with t ht
    exact H.outside t ht z hz
  exact (H.diff hh z).unique ((hasFDerivAt_const (0:ℝ) h).congr_of_eventuallyEq he)

include H in
lemma diff_smooth (p : Z × Z) (hp : p.1 ∈ U) : ContDiffAt ℝ ∞ (dSlice F) p :=
  ((H.smooth p hp).fderiv_right (m:=∞) (by simp)).clm_comp contDiffAt_const

include H in
lemma step (v : Z) : CompactSmooth U K (fun p => dSlice F p v) := by
  refine ⟨H.op,H.compact,fun p hp => (H.diff_smooth p hp).clm_apply contDiffAt_const,?_⟩
  intro h hh z hz
  rw [H.diff_outside hh hz]
  rfl

include H in
lemma operator {h : Z} (hh : h ∈ U) :
    ∃ D : Z →L[ℝ] (Z →ᵇ ℝ), ∀ v z, D v z = dSlice F (h,z) v := by
  let L : Z →ₗ[ℝ] (Z →ᵇ ℝ) :=
    { toFun := fun v => Slice (fun p => dSlice F p v) h
      map_add' := by
        intro v w
        ext z
        change _ = Slice _ h z + Slice _ h z
        rw [(H.step (v+w)).eval hh,(H.step v).eval hh,(H.step w).eval hh,map_add]
      map_smul' := by
        intro c v
        ext z
        change _ = c • (Slice _ h z)
        rw [(H.step (c • v)).eval hh,(H.step v).eval hh,map_smul] }
  exact ⟨L.toContinuousLinearMap,fun v z => (H.step v).eval hh z⟩

include H in
lemma has {h : Z} (hh : h ∈ U) : ∃ D : Z →L[ℝ] (Z →ᵇ ℝ),
    HasFDerivAt (Slice F) D h ∧ ∀ v z, D v z = dSlice F (h,z) v := by
  obtain ⟨D,hD⟩ := H.operator hh
  refine ⟨D,?_,hD⟩
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have he : ∀ᶠ t in 𝓝 h, ∀ z ∈ K, ‖dSlice F (t,z) - dSlice F (h,z)‖ ≤ ε := by
    apply H.compact.eventually_forall_of_forall_eventually
    intro z _
    have hx : ContinuousAt (fun p : Z × Z => (h,p.2)) (h,z) := continuousAt_const.prodMk_nhds continuousAt_snd
    have hy : ContinuousAt (fun p : Z × Z => dSlice F (h,p.2)) (h,z) :=
      (H.diff_smooth (h,z) hh).continuousAt.tendsto.comp hx.tendsto
    have hc : ContinuousAt (fun p : Z × Z => ‖dSlice F p - dSlice F (h,p.2)‖) (h,z) :=
      ((H.diff_smooth (h,z) hh).continuousAt.sub
        hy).norm
    exact hc.eventually (ge_mem_nhds (by simpa using hε))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (H.op.mem_nhds hh) he)
  filter_upwards [Metric.ball_mem_nhds h hr] with t ht
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro z
  change ‖Slice F t z - Slice F h z - D (t-h) z‖ ≤ ε * ‖t-h‖
  rw [H.eval (hs ht).1,H.eval hh,hD]
  apply (convex_ball h r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun s hsr => (H.diff (hs hsr).1 z).hasFDerivWithinAt) _ (Metric.mem_ball_self hr) ht
  intro s hsr
  by_cases hz : z ∈ K
  · exact (hs hsr).2 z hz
  rw [H.diff_outside (hs hsr).1 hz,H.diff_outside hh hz,sub_self,norm_zero]
  exact hε.le

include H in
theorem regular (n : ℕ) : ContDiffOn ℝ n (Slice F) U := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    intro h hh
    exact (H.has hh).choose_spec.1.continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_apply H.op.uniqueDiffOn]
    refine ⟨fun h hh => (H.has hh).choose_spec.1.differentiableAt.differentiableWithinAt,
      (by simp),?_⟩
    intro v
    apply (ih (H.step v)).congr
    intro h hh
    obtain ⟨D,hd,he⟩ := H.has hh
    rw [hd.hasFDerivWithinAt.fderivWithin (H.op.uniqueDiffOn h hh)]
    ext z
    rw [he,(H.step v).eval hh]

end CompactSmooth
#print axioms CompactSmooth.regular

end PolarVolumes.LocalLift.Sobolev.Dirichlet
