import Results.CAtlasLocal
import Results.CAtlasClassical
import Results.EBanachNormalizeJet
import Results.EBanachPatch
noncomputable section
namespace PolarVolumes.LocalLift.PathCompact
open Set Filter MeasureTheory Metric Schauder Sobolev Sobolev.Dirichlet
open scoped Topology ContDiff Matrix MatrixOrder 
set_option maxHeartbeats 430000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 360000

open Schauder.Newton.Affine
variable {V : Set Z} {v : Z → ℝ} {B : ℝ}

def fullTrace (v : Z4 → ℝ) (z : Z4) : ℝ :=
  ∑ i : Idx, fderiv ℝ (fderiv ℝ v) z (axis i) (axis i)

lemma trace_div (hv : ContDiff ℝ 2 v) :
    Sobolev.divergence (fun _ => 1) v = fullTrace v := by
  funext z
  have hd := (hv.fderiv_right (m:=1) (by norm_num)).differentiable (by simp) z
  unfold Sobolev.divergence fullTrace
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Sobolev.flux (fun _ => 1) v i = fun z => fderiv ℝ v z (axis i) := by
    funext x
    simp only [Sobolev.flux,Matrix.one_mulVec,realGrad]
  rw [realGrad,h]
  rw [fderiv_clm_apply hd (differentiableAt_const (axis i))]
  simp


lemma mass_bound {X : Scalar V} (ho : IsOpen V) (hk : IsCompact (closure V))
    (hb : ∀ z ∈ V, ‖v z‖ ≤ B) (hp : ⇑X =ᵐ[volume.restrict V] v) :
    ‖X‖ ≤ Real.sqrt (volume.real V * B^2) := by
  have : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩
  apply Real.le_sqrt_of_sq_le
  rw [norm_sq _ hp]
  have hv' := (Lp.memLp X).ae_eq hp
  have h := integral_mono_ae (μ:=volume.restrict V) hv'.integrable_sq (integrable_const (B^2))
    (show ∀ᵐ z ∂volume.restrict V, v z ^ 2 ≤ B ^ 2 from by
      filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
      apply sq_le_sq.mpr
      rw [← Real.norm_eq_abs]; exact (hb z hz).trans (le_abs_self B))
  simpa [setIntegral_const] using h


lemma trace_L2 (ho : IsOpen V) (hk : IsCompact (closure V)) (hv : ContDiff ℝ 2 v)
    (ht : ∀ z ∈ V, ‖fullTrace v z‖ ≤ B) :
    MemLp (fullTrace v) 2 (volume.restrict V) := by
  have : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono subset_closure).trans_lt hk.measure_lt_top⟩
  have ht' : Continuous (fullTrace v) := by
    have hh := (hv.fderiv_right (m:=1) (by norm_num)).continuous_fderiv (by simp)
    unfold fullTrace
    apply continuous_finsetSum
    intro i _
    exact (hh.clm_apply (continuous_const (y:=axis i))).clm_apply (continuous_const (y:=axis i))
  have hm : MemLp (fullTrace v) 2 (volume.restrict V) := by
    apply MemLp.of_bound ht'.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz using ht z hz
  exact hm

/-- An actual smooth potential and its trace yield the weak data with a
common, solution-independent L² bound. -/
theorem trace_weak (ho : IsOpen V) (hk : IsCompact (closure V)) (hv : ContDiff ℝ 2 v)
    (hb : ∀ z ∈ V, ‖v z‖ ≤ B) (ht : ∀ z ∈ V, ‖fullTrace v z‖ ≤ B) :
    ∃ (x G : Scalar V) (u : ℕ → Z → ℝ) (g : Idx → Scalar V),
      (⇑x =ᵐ[volume.restrict V] v) ∧ (⇑G =ᵐ[volume.restrict V] fullTrace v) ∧
      WeakDiv (fun _ => 1) g G ∧ ApproxJet V u (⇑x) (fun i => ⇑(g i)) ∧
      ‖x‖ ≤ Real.sqrt (volume.real V * B^2) := by
  have hm := trace_L2 ho hk hv ht
  have hs : SmoothCoeff V (fun _ => 1) := fun _ _ _ _ => contDiffAt_const
  obtain ⟨u,hu⟩ := classical_approx ho hk hv
  obtain ⟨P,hp,_⟩ := realize ho hu
  refine ⟨P none,hm.toLp _,u,fun i => P (some i),hp.mass,hm.coeFn_toLp,
    classical_weak (a:=fun _ => 1) (H:=hm.toLp _) ho hs hv hp ?_,?_,mass_bound ho hk hb hp.mass⟩
  · rw [trace_div hv]
    exact hm.coeFn_toLp
  · exact ⟨hu.smooth,Lp.stronglyMeasurable _,fun _ => Lp.stronglyMeasurable _,
      rep_congr hu.mass hp.mass.symm,fun i => rep_congr (hu.grad i) (hp.grad i).symm⟩
#print axioms trace_weak
end PolarVolumes.LocalLift.PathCompact
