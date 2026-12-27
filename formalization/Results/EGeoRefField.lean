import Results.EGeoRefSmooth
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace FluxJet
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ}

open Transverse.Label

theorem reference_field [Finite I] (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (f : Plane → ℝ)
    (hf : ∀ i x, x ∈ closure (A.U i) → ContDiffAt ℝ ∞ (f ∘ A.proj i) x) :
    ∃ R : A.ZeroSpace α, ∀ q ∈ body v z, descend R q = f q := by
  obtain ⟨R,hR⟩ := H.smooth_field ha hl (fun i => f ∘ A.proj i)
    (fun i x hx => (hf i x hx).of_le (by simp))
  have hc : R ∈ Lifted.compatible (A.weight α) A.point := by
    intro x y h
    rw [hR,hR]
    exact congrArg f h
  refine ⟨⟨R,hc⟩,fun q hq => ?_⟩
  obtain ⟨x,rfl⟩ := show q ∈ range A.point from H.2.symm ▸ hq
  rw [descend_site]
  exact hR x

theorem cleared_lift (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (b : ℝ) (i : I) (x : Z4) (hx : x ∈ closure (A.U i)) :
    ContDiffAt ℝ ∞ (cleared v F z h k b ∘ A.proj i) x := by
  obtain ⟨s,hs,a,hu,hp⟩ := H.1 i
  rw [hp]
  rw [hu] at hx
  refine cleared_smooth h k dh dk hd b _ (lift_smooth _ _) ?_
  filter_upwards [y_smooth.continuous.continuousAt.eventually
    (a.patch.domain.mem_nhds (a.valid hx))] with w hw
  exact a.patch.mem ⟨hw,y_quadrant w⟩

theorem initial_field [Finite I] (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z)) (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (b : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    ∃ R : A.ZeroSpace α, ∀ x, descend R (U.q x) = ricci (fun t => U.ψ t - b) U.q x := by
  intro U
  obtain ⟨R,hR⟩ := reference_field H ha hl _ (cleared_lift h k dh dk hd H b)
  exact ⟨R,fun x => (hR _ (interior_subset (U.mem x))).trans
    (ricci_cleared height hv h k dh dk hd hk b x).symm⟩

theorem second_field [Finite I] (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (hk : IsCompact (body v z)) (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (b : ℝ) {f₀ : Plane → ℝ} {p₀ : Plane → Plane} {t c : ℝ}
    (B : Primal (body v z) f₀ p₀) (ht : t ≠ 1) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    Equation (fun x => U.ψ x - b) f₀ U.q p₀ t c →
    ∃ R : A.ZeroSpace α, ∀ x, descend R (U.q x) = 3 * ((U.ψ x - b) - f₀ x) := by
  intro U he
  obtain ⟨R,hR⟩ := reference_field H ha hl
    (fun q => (-cleared v F z h k b q - c)/(1-t))
    (fun i x hx => ((cleared_lift h k dh dk hd H b i x hx).neg.sub contDiffAt_const).div_const _)
  refine ⟨R,fun x => ?_⟩
  have hj := deshift (U.primal.shift b) B he x
  have hu : ricci (fun t => U.ψ t - b) U.q x = cleared v F z h k b (U.q x) :=
    ricci_cleared height hv h k dh dk hd hk b x
  rw [hR _ (interior_subset (U.mem x)),← hu,ricci,hj,
    Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num : (9:ℝ) ≠ 0)
      (Real.exp_pos _).ne',Real.log_mul (by norm_num : (9:ℝ) ≠ 0) (Real.exp_pos _).ne',
      Real.log_exp,Real.log_exp,div_eq_iff (sub_ne_zero.mpr (Ne.symm ht))]
  unfold path
  ring

#print axioms initial_field
#print axioms second_field
end FluxJet
end PolarVolumes.LocalLift
