import Results.CAtlasLocal
import Results.CAtlasForcing
import Results.CTestData
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 360000
variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
  {A : Cover I Z4 Plane} {α : ℝ}
  (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
  {k : Plane → Plane} (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)
  (hd : ∀ q ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) q)
  (U : Barrier (body v z)) (hU : U.g = Weight.grad v F z k)

open Schauder.Newton.Affine (transfer_pos local_weak_upgrade product_estimate)

include hv dk hd hU in
theorem Genuine.extend_chart (H : Genuine v z A) (ha : 0 < α) (hl : α < 1) (r : ℝ)
    {s : Set Plane} (a : LiftDomain v z s) {w : Z4} (hw : y w ∈ a.D) :
    ∃ W : Set Z4, IsOpen W ∧ w ∈ W ∧ ∃ C : ℝ,
      ∀ (m g : Model.L (body v z) ℝ) (b : A.ZeroSpace α) (d : ℝ),
        ⇑g =ᵐ[volume.restrict (body v z)] descend b →
        WeakChartLift U r d g m →
        ∃ f : Z4 → ℝ, Schauder.Jet W α (C*(‖m‖+‖b‖+|d|)) f ∧
          f =ᵐ[volume.restrict W] ⇑m ∘ liftPoint a.T a.q₀ := by
  let p := liftPoint a.T a.q₀
  obtain ⟨t,ht,hwt,hmt,hct,hyt⟩ := small_lift a.T a.q₀ (p w) a.D a.patch.domain
    (by unfold p; rw [corner_lift]; exact hw)
  let D := domain a.T a.q₀ t
  let S := remainder v F z a.T a.q₀ a.i a.j k
  have hK : t ∩ sector a.T a.q₀ ⊆ body v z := by
    rw [Patch.sector_eq v z a.patch t hmt]; exact inter_subset_right
  have hK' : body v z ∩ t ⊆ sector a.T a.q₀ := by
    intro q hq
    exact (show q ∈ t ∩ sector a.T a.q₀ from by
      rw [Patch.sector_eq v z a.patch t hmt]; exact ⟨hq.2,hq.1⟩).2
  obtain ⟨hN,⟨l,hpos,hel⟩,hc⟩ := a.patch.geometry hv dk hd U hU (s:=t) hct hyt
  have hcl : SmoothCoeff (closure D) (inverseBlock S) := by
    intro x hx
    have hy := hyt hx
    exact smoothInverse S x (a.patch.smooth dk F ⟨hy,y_quadrant _⟩)
      (a.patch.positive hv dk hd U hU x hy)
  have hp := transfer_pos (z:=w) (B:=inverseBlock S) (a.patch.positive hv dk hd U hU w hw).inv
  obtain ⟨V,hV,L,hL,hb⟩ := H.local_forcing ha a hw
  obtain ⟨W,ho,hw',hi,B,hB,hsol⟩ := local_weak_upgrade ha hl (domain_open a.T a.q₀ ht)
    hc (show w ∈ D from hwt) hp hV r
  let P := pull a.T a.q₀ ht hK
  refine ⟨W,ho,hw',B*(‖P‖+L+1),?_⟩
  intro m g b d hg hweak
  obtain ⟨G,u,j,heq,happ,_,hdiv⟩ := hweak a.T a.q₀ t S ht hK hK' hN hct l hpos hel hcl
  have hm := pull_value a.T a.q₀ ht hK m
  have hgb := pull_ae a.T a.q₀ ht hK (P:=fun q => g q = descend b q) hg
  have eq : ∀ᵐ x ∂volume.restrict D, G x + r * P m x =
      (descend b ∘ p ∘ fourEquiv.symm) (fourEquiv x) + d := by
    filter_upwards [heq,hm,hgb] with x hx hm' hg'
    change G x + r * pull a.T a.q₀ ht hK m x = _
    rw [hx,hm',hg']
    simp [p,sub_add_cancel]
  obtain ⟨f,hf,hfm⟩ := hsol _ d _ (mul_nonneg hL.le (norm_nonneg b)) (hb b) hdiv happ eq
  refine ⟨f,hf.local_eq Subset.rfl ho (fun _ _ => rfl) ?_,
    hfm.trans (ae_mono (Measure.restrict_mono hi le_rfl) hm)⟩
  rw [mul_assoc B]
  apply mul_le_mul_of_nonneg_left _ hB
  have ht₁ := product_estimate (norm_nonneg P) hL.le (norm_nonneg m) (norm_nonneg b)
  have ht₂ := product_estimate (add_nonneg (norm_nonneg P) hL.le) zero_le_one
    (add_nonneg (norm_nonneg m) (norm_nonneg b)) (abs_nonneg d)
  change ‖P m‖ + _ + _ ≤ _
  linarith only [ht₁,ht₂,P.le_opNorm m]

#print axioms Genuine.extend_chart
end PolarVolumes.LocalLift
