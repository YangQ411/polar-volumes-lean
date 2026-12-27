import Results.DInverseMain

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted MeasureTheory Input Linearization Sobolev
open Linearization.Model Sublevel
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 560000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {φ₀ : Plane → ℝ} {p₀ : Plane → Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ₀ p₀)
    (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)

include hz H ha hl in
/-- Functional controls on one and the same geometric inverse. The
constant-input formula tests both terms of the augmented map for arbitrary
normalization. The last inequality also tests stability under differences. -/
theorem geometric_inverse_controls [Nonempty ι] (b r : ℝ) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    Normalized f φ₀ p₀ → InverseStage f φ₀ U.q p₀ r →
    ∃ (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α) (n : A.TwoSpace α →L[ℝ] ℝ)
      (a : A.TwoSpace α) (B : (A.TwoSpace α × ℝ) ≃L[ℝ] (A.ZeroSpace α × ℝ)) (C : ℝ),
      let V := volume.real (body v z)
      let i := A.inclusion α
      let data := fun (u : A.TwoSpace α) (d : ℝ) => (L u + r • i u - d • i a, n u)
      0 < C ∧ GeometricOperator v F z k α L ∧
      (∀ x, (i a).val.val.1 x = 1) ∧
      (∀ u, n u = ∫ x, jetValue u (U.q x) ∂jacMeasure p₀) ∧
      (∀ u d, B (u,d) = data u d) ∧
      (∀ g β, data (B.symm (g,β)).1 (B.symm (g,β)).2 = (g,β)) ∧
      (∀ u d, B.symm (data u d) = (u,d)) ∧
      (∀ u d, data u d = (0,0) → u = 0 ∧ d = 0) ∧
      (∀ u d w c, data u d = data w c → u = w ∧ d = c) ∧
      V ≠ 0 ∧
      (∀ γ β : ℝ, B.symm (γ • i a, β) = ((β / V) • a,r * (β / V) - γ)) ∧
      (r = 0 → ∀ g β, (B.symm (g,β)).2 = -(∫ y in body v z, descend g y) / V) ∧
      (∀ g β, ‖(B.symm (g,β)).1‖ + |(B.symm (g,β)).2| ≤ C * (‖g‖ + |β|)) ∧
      ∀ g β g' β', ‖(B.symm (g,β)).1 - (B.symm (g',β')).1‖ +
        |(B.symm (g,β)).2 - (B.symm (g',β')).2| ≤ C * (‖g - g'‖ + |β - β'|) := by
  intro U f hn hs
  obtain ⟨W,hw,m,R,L,n,a,X,B,C,hC,_,_,_,_,hL,hmean,_,hone,hnvol,hne,hLa,
    _,_,_,hB,hout⟩ := geometric_augmented_equiv height hv hz T h k dh dk hd H ha hl b r hn hs
  have hv0 : volume.real (body v z) ≠ 0 := hnvol ▸ hne
  refine ⟨L,n,a,B,C,hC,hL,hone,hmean,hB,?_,?_,?_,?_,hv0,?_,?_,?_,?_⟩
  · intro g β
    exact (hB _ _).symm.trans (B.apply_symm_apply (g,β))
  · intro u d
    exact (congrArg B.symm (hB u d).symm).trans (B.symm_apply_apply (u,d))
  · intro u d he
    have e : B (u,d) = B (0,0) := (hB u d).trans (he.trans (map_zero B).symm)
    exact Prod.mk.inj (B.injective e)
  · intro u d w c he
    exact Prod.mk.inj (B.injective ((hB u d).trans (he.trans (hB w c).symm)))
  · intro γ β
    apply B.injective
    rw [B.apply_symm_apply,hB,map_smul,map_smul,map_smul,hLa,smul_zero,
      zero_add,smul_smul,hnvol,smul_eq_mul,div_mul_cancel₀ _ hv0]
    refine Prod.ext ?_ rfl
    exact (congrArg (fun x : ℝ => x • A.inclusion α a)
      (sub_sub_cancel (r * (β / volume.real (body v z))) γ).symm).trans
        (sub_smul _ _ (A.inclusion α a))
  · intro hr g β
    exact (hout g β).2.2.2 hr
  · intro g β
    exact (hout g β).2.2.1
  · intro g β g' β'
    have e : B.symm (g-g',β-β') = B.symm (g,β) - B.symm (g',β') :=
      map_sub B.symm (g,β) (g',β')
    have hb := (hout (g-g') (β-β')).2.2.1
    rw [e] at hb
    exact hb

#print axioms geometric_inverse_controls
end PolarVolumes.LocalLift
