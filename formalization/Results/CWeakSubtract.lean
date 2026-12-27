import Results.CWeakParticular
import Results.CWeakDiv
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

theorem coeff_bound (hk : IsCompact (closure V)) (hc : SmoothCoeff (closure V) a) :
    ∃ B : ℝ, ∀ z ∈ V, ∀ i j, |a z i j| ≤ B := by
  have h (p : Idx × Idx) := hk.exists_bound_of_continuousOn (f:=fun z => a z p.1 p.2)
    (fun z hz => (hc z hz p.1 p.2).continuousAt.continuousWithinAt)
  choose C hC using h
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  exact ⟨B,fun z hz i j => (hC (i,j) z (subset_closure hz)).trans
    (hB (mem_range_self (i,j)))⟩

lemma sub_rep {u v : Ambient V} {f k : Z → ℝ} {g l : Idx → Z → ℝ}
    (hu : Represents u f g) (hv : Represents v k l) :
    Represents (u-v) (fun z => f z - k z) (fun i z => g i z - l i z) :=
  ⟨(Lp.coeFn_sub (u none) (v none)).trans (hu.mass.sub hv.mass),
    fun i => (Lp.coeFn_sub (u (some i)) (v (some i))).trans ((hu.grad i).sub (hv.grad i))⟩

lemma rep_norm (hk : IsCompact (closure V)) {u : Scalar V} {f : Z → ℝ} {N : ℝ}
    (he : ⇑u =ᵐ[volume.restrict V] f) (hb : ∀ z, |f z| ≤ N) :
    ‖u‖ ≤ Real.sqrt (volume.real V) * N := by
  have hm : volume V < ⊤ := (measure_mono subset_closure).trans_lt hk.measure_lt_top
  have hi : IntegrableOn (fun _ : Z => N^2) V := integrableOn_const hm.ne
  have h : ‖u‖^2 ≤ volume.real V * N^2 := by
    rw [norm_sq _ he,← smul_eq_mul,← setIntegral_const]
    apply integral_mono ((Lp.memLp u).ae_eq he).integrable_sq hi
    intro z
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hb z) 2
  have hn := (abs_nonneg _).trans (hb 0)
  simpa only [Real.sqrt_mul (measureReal_nonneg : 0 ≤ volume.real V),
    Real.sqrt_sq hn, Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt h

theorem subtract (ho : IsOpen V) (hk : IsCompact (closure V))
    (hc : SmoothCoeff (closure V) a) {s N : ℝ} {v : Z → ℝ} (hv : ContDiff ℝ 2 v)
    (hb : ∀ z, |v z| ≤ N)
    {Y : Ambient V} {W : Scalar V} {w : ℕ → Z → ℝ} {f : Z → ℝ} {g : Idx → Z → ℝ}
    (hy : Represents Y f g) (hj : ApproxJet V w f g)
    (hf : WeakFirst (Y none) (fun i => Y (some i))) (hd : WeakDiv a (fun i => Y (some i)) W)
    (he : ∀ᵐ z ∂volume.restrict V, Sobolev.divergence a v z + s * v z = W z + s * Y none z) :
    ∃ (R : Ambient V) (u : ℕ → Z → ℝ) (G : Idx → Z → ℝ),
      Represents R (fun z => f z - v z) G ∧ ApproxJet V u (fun z => f z - v z) G ∧
      WeakFirst (R none) (fun i => R (some i)) ∧
      (∀ y : zeroSpace V, value a s R y.val = 0) ∧
      ‖R none‖ ≤ ‖Y none‖ + Real.sqrt (volume.real V) * N := by
  have ha : SmoothCoeff V a := fun z hz => hc z (subset_closure hz)
  obtain ⟨B,hB⟩ := coeff_bound hk hc
  obtain ⟨P,H,u,hp,hfp,hdp,heq,hjp⟩ := particular ho hk ha hv he
  obtain ⟨h₁,h₂⟩ := same_force_remainder ho ha hB hf hfp hd hdp heq
  exact ⟨Y-P,_,_,sub_rep hy hp,hj.sub hjp,h₁,h₂,(norm_sub_le (Y none) (P none)).trans
    (add_le_add_right (rep_norm hk hp.mass hb) _)⟩

#print axioms subtract
end PolarVolumes.Schauder.Newton.Affine