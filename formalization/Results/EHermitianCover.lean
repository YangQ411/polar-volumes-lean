import Results.EHermitianExtend
import Results.EHermitianRatio
import Results.EExpoUniform
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

namespace Expo
open OpenPath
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


include H ha hl height hv dh dk hd in
theorem hermitian_cover (hk : IsCompact (body v z)) (b : ℝ)
    (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
    (hq : GeometricPolynomial v F z k L Q)
    (S : I → Set Plane) (hs : ∀ i, IsOpen (S i)) (a : ∀ i, LiftDomain v z (S i))
    (hu : ∀ i, A.U i = domain (a i).T (a i).q₀ (S i))
    (hp : ∀ i, A.proj i = liftPoint (a i).T (a i).q₀) :
    ∃ (G : OpenPath.Block (X0 (A.weight α) id))
      (D : OpenPath.Block (A.TwoSpace α →L[ℝ] X0 (A.weight α) id)) (δ : ℝ),
      0 < δ ∧ (∀ x : A.Site, atSite G x = basic (a x.i) F h k b x.x) ∧
      (∀ x : A.Site, δ ≤ (atSite G x).a ∧ δ ≤ determinant (atSite G x)) ∧
      (∀ x : A.Site, ∃ g, InverseJet (coord (R (a x.i) F k)) x.x g) ∧
      (∀ (u : A.TwoSpace α) (x : A.Site) (g : Z → Z), InverseJet (coord (R (a x.i) F k)) x.x g →
        atInc D u x = complexHess ((jetValue u ∘ A.proj x.i) ∘ g) (coord (R (a x.i) F k) x.x)) ∧
      (∀ u x, determinant (plus (atSite G x) (atInc D u x)) / determinant (atSite G x) =
        1 + descend (L u + Q u u) (A.point x)) ∧
      ∀ᶠ u in 𝓝 (0:A.TwoSpace α), ∀ x,
        let V := plus (atSite G x) (atInc D u x)
        Positive V ∧ 0 < determinant V ∧
          descend (ratioLog L Q u) (A.point x) =
            Real.log (determinant V / determinant (atSite G x)) := by
  obtain ⟨G,D,δ,hδ,hG,hb,hinv,hD⟩ :=
    frame_fields hv h k dh dk hd height hk b H ha hl S hs a hu
  let U := Weight.asBarrier v F z h k hv dh dk hd height hk
  have ht (u : A.TwoSpace α) (x : A.Site) :
      determinant (plus (atSite G x) (atInc D u x)) / determinant (atSite G x) =
        1 + descend (L u + Q u u) (A.point x) := by
    apply (div_eq_iff (hδ.trans_le (hb x).2).ne').mpr
    refine extend_blocks H ha U G D u _ ?_ x
    rintro ⟨i,w,hw⟩ hq'
    have hD' : y w ∈ (a i).D := (a i).valid (subset_closure (show w ∈ domain (a i).T (a i).q₀ (S i) by rwa [← hu]))
    obtain ⟨g,hg⟩ := hinv ⟨i,w,hw⟩
    rw [hG,hD _ _ _ hg,← actual_eq hg ((lifted_c2 u i ha).contDiffAt ((A.op i).mem_nhds hw))]
    simp only [Cover.point,hp] at hq' ⊢
    exact interior_ratio height hv h k dh dk hd H ha hk b (a i) w hD' hq' u L Q hq
  refine ⟨G,D,δ,hδ,hG,hb,hinv,hD,ht,?_⟩
  obtain ⟨_,_,_,_,hpos⟩ := hermitian_log G D hδ (fun x => (hb x).1) (fun x => (hb x).2)
  filter_upwards [hpos,OpenPath.smooth_log L Q] with u hv hu x
  refine ⟨(hv x).1,(hv x).2.1,?_⟩
  rw [ht,descend_site,descend_site]
  exact (hu.2 x).2

#print axioms hermitian_cover
end Expo
end PolarVolumes.LocalLift
