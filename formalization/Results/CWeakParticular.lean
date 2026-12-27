import Results.CWeakIBP
import Results.CWeakJet
import Results.HomogeneousRemainder
import Results.HomogeneousSmoothing
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 180000

variable {V D : Set Z} {a : Z → Block} {S : M} {ρ : ℝ} {x₀ : E}

variable {v : Z → ℝ} {s : ℝ}

lemma rep_congr {u : ℕ → Z → ℝ} {f g : Z → ℝ} (h : RepLimit V u f)
    (he : f =ᵐ[volume.restrict V] g) : RepLimit V u g := by
  obtain ⟨m,x,hm,hx,ht⟩ := h
  exact ⟨m,x,hm,hx.trans he,ht⟩

theorem classical_approx (ho : IsOpen V) (hk : IsCompact (closure V)) (hv : ContDiff ℝ 2 v) :
    ∃ u, ApproxJet V u v (fun i z => realGrad v z i) := by
  obtain ⟨k,u,he,hu⟩ := local_approx (f:=v) ho hk subset_closure isOpen_univ
    (Set.subset_univ _) (fun _ _ => (hv.of_le (m:=1) (by norm_num)).contDiffAt)
  have hd (i : Idx) : Continuous (fun z => realGrad v z i) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  refine ⟨u,hu.smooth,hv.continuous.stronglyMeasurable,fun i => (hd i).stronglyMeasurable,
    rep_congr hu.mass ?_,fun i => rep_congr (hu.grad i) ?_⟩
  · filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    exact (he z (subset_closure hz)).eq_of_nhds
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  simp only [realGrad,(he z (subset_closure hz)).fderiv_eq]

theorem classical_weak (ho : IsOpen V) (hc : SmoothCoeff V a) (hv : ContDiff ℝ 2 v)
    {P : Ambient V} {H : Scalar V} (hp : Represents P v (fun i z => realGrad v z i))
    (he : ⇑H =ᵐ[volume.restrict V] Sobolev.divergence a v) :
    WeakDiv a (fun i => P (some i)) H := by
  intro θ ht
  refine Eq.trans (integral_congr_ae ((EventuallyEq.rfl (f:=θ)).mul he)) ?_
  refine (classical_div hc ho hv ht).trans ?_
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  apply integral_congr_ae
  filter_upwards [hp.grad j] with z hz
  rw [hz]

theorem particular (ho : IsOpen V) (hk : IsCompact (closure V))
    (hc : SmoothCoeff V a) (hv : ContDiff ℝ 2 v)
    {Y : Ambient V} {W : Scalar V} (he : ∀ᵐ z ∂volume.restrict V,
      Sobolev.divergence a v z + s * v z = W z + s * Y none z) :
    ∃ (P : Ambient V) (H : Scalar V) (u : ℕ → Z → ℝ),
      Represents P v (fun i z => realGrad v z i) ∧
      WeakFirst (P none) (fun i => P (some i)) ∧
      WeakDiv a (fun i => P (some i)) H ∧
      (∀ᵐ z ∂volume.restrict V, W z + s * Y none z = H z + s * P none z) ∧
      ApproxJet V u v (fun i z => realGrad v z i) := by
  obtain ⟨u,hu⟩ := classical_approx ho hk hv
  obtain ⟨P,hp,hf⟩ := realize ho hu
  let H := W + s • Y none - s • P none
  have hh : ⇑H =ᵐ[volume.restrict V] Sobolev.divergence a v := by
    filter_upwards [he,hp.mass,Lp.coeFn_sub (W + s • Y none) (s • P none),
      Lp.coeFn_add W (s • Y none), Lp.coeFn_smul s (Y none), Lp.coeFn_smul s (P none)]
      with z hz hP h1 h2 h3 h4
    unfold H
    rw [h1,Pi.sub_apply,h2,Pi.add_apply,h3,h4,Pi.smul_apply,Pi.smul_apply,hP,smul_eq_mul,
      smul_eq_mul,← hz,add_sub_cancel_right]
  refine ⟨P,H,u,hp,hf,classical_weak ho hc hv hp hh,?_,hu⟩
  filter_upwards [hh,he,hp.mass] with z h1 h2 h3
  rw [h1,h3,h2]

#print axioms particular
end PolarVolumes.Schauder.Newton.Affine