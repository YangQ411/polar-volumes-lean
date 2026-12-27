import Results.GLimitPrimal
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


namespace Expo
open Transverse.Label OpenPath
variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane}
    {s : Set Plane} (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (dh : ∀ y ∈ body v z, HasFDerivAt (fun _ : Plane => (0:ℝ)) (cot 0) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ (fun _ : Plane => (0:Plane)) y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ (fun _ : Plane => (0:Plane))) y)
    (hk : IsCompact (body v z)) (b : ℝ)

open PathCompact Schauder



/-- The same subsequence controls all fixed lifted charts and the true
primal gradients. The scalar is retained through reconstruction. -/
theorem joint_limit_II (H : Genuine v z A) :
    let U := Weight.asBarrier v F z (fun _ => 0) (fun _ => 0) hv dh dk hd height hk
    let φ₀ := fun y => U.ψ y - b
    ∀ T : PathData (body v z) φ₀ U.q, ∀ {δ : ℝ}, 0 < δ → FixedMetricII height hv T δ → UniformLipII →
    ∀ (f : ℕ → Plane → ℝ) (p : ℕ → Plane → Plane) (t c : ℕ → ℝ) (t₀ : ℝ),
      Tendsto t atTop (𝓝 t₀) →
      (∀ n, t n ∈ Ico δ 1) →
      (∀ n, Primal (body v z) (f n) (p n) ∧ Normalized (f n) φ₀ U.q ∧
        Equation (f n) φ₀ (p n) U.q (t n) (c n) ∧ Reconstructed height hv T.target (f n) (p n)) →
      ∃ w : ℕ → Plane → ℝ, (∀ n, ContDiff ℝ ∞ (w n) ∧ ∀ x, w n (U.q x) = f n x - φ₀ x) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (c₀ : ℝ) (W : Plane → ℝ),
        Tendsto (t ∘ σ) atTop (𝓝 t₀) ∧ Tendsto (c ∘ σ) atTop (𝓝 c₀) ∧ ContinuousOn W (body v z) ∧
        (∀ q ∈ body v z, Tendsto (fun n => w (σ n) q) atTop (𝓝 (W q))) ∧
        let u := fun x => φ₀ x + W (U.q x)
        let q := baseGrad u
        Primal (body v z) u q ∧ Normalized u φ₀ U.q ∧
        Equation u φ₀ q U.q t₀ c₀ ∧ Reconstructed height hv T.target u q ∧
        (∀ x, Tendsto (fun n => f (σ n) x) atTop (𝓝 (u x)) ∧
          Tendsto (fun n => p (σ n) x) atTop (𝓝 (q x)) ∧
          Tendsto (fun n => jacobian (p (σ n)) x) atTop (𝓝 (jacobian q x)) ∧
          Tendsto (fun n => Real.log (jacobian (p (σ n)) x / jacobian U.q x)) atTop
            (𝓝 (Real.log (jacobian q x / jacobian U.q x)))) ∧
        ∀ {s : Set Plane} (a : LiftDomain v z s), IsOpen s →
          ∀ x ∈ domain a.T a.q₀ s, ContDiffAt ℝ ∞ (pull a W) x ∧
          ∃ g, InverseJet (coordinate a F) x g ∧
            determinant (complexHess ((refPot a F b + pull a W) ∘ g) (coordinate a F x)) =
              determinant (complexHess (refPot a F b ∘ g) (coordinate a F x)) *
                Real.exp (refRicci a F b x - 3*t₀*pull a W x + c₀) ∧
            ∀ᶠ y in 𝓝 (coordinate a F x),
              Tendsto (fun n => chartEntries ((refPot a F b + pull a (w (σ n))) ∘ g) y) atTop
                (𝓝 (chartEntries ((refPot a F b + pull a W) ∘ g) y)) := by
  intro U φ₀ T δ hδ hm hl f p t c t₀ ht₀ ht h
  have hr : EntropyReference height hv T.target φ₀ U.q := ⟨dh,dk,hd,b,rfl,rfl⟩
  have hmb := hm
  obtain ⟨M,D,B,R,_,_,_,hctrl⟩ := hmb
  choose w hw he using fun n => second_fixed_rep height hv T H hr (h n).1 (h n).2.2.1 (ht n).2
    (D:=D) (fun x => ((hctrl _ _ _ _ (ht n) (h n).1 (h n).2.1 (h n).2.2.1 (h n).2.2.2).1.2 x).2.2)
    (h n).2.2.2
  obtain ⟨σ,hσ,c₀,W,ht',hc',hWcont,hW,hn,hj⟩ :=
    extract_passage_II height hv dh dk hd hk b H T hδ hm hl w f p t c t₀ ht₀ ht
      (fun n => ⟨(h n).1,(h n).2.1,(h n).2.2.1,(h n).2.2.2,hw n,he n⟩)
  have hsm : ∀ i, ContDiffOn ℝ ∞ (W ∘ A.proj i) (A.U i) := by
    intro i
    obtain ⟨s,ho,a,hU,hp⟩ := H.1 i
    rw [hp,hU]
    exact fun x hx => (hj a ho x hx).1.contDiffWithinAt
  have hr' := second_lift_determinant height hv dh dk hd hk b H W hsm t₀ c₀ (by
    intro i s a ho hU _ x hx
    obtain ⟨g,hg,hdet,_⟩ := (hj a ho x (hU ▸ hx)).2
    exact ⟨g,hg,hdet⟩)
  obtain ⟨P,hF,hR⟩ := exact_second_limit height hv T H hr W hWcont hsm t₀ c₀ hr'
  let u := fun x => φ₀ x + W (U.q x)
  have hu (x : Plane) : Tendsto (fun n => f (σ n) x) atTop (𝓝 (u x)) := by
    have he' : ∀ n, w n (U.q x) = f n x - φ₀ x := fun n => he n x
    simpa only [he',add_sub_cancel] using
      (tendsto_const_nhds (x:=φ₀ x)).add (hW _ (interior_subset (U.mem x)))
  refine ⟨w,fun n => ⟨hw n,he n⟩,σ,hσ,c₀,W,ht',hc',hWcont,hW,P,hn,hF,hR,?_,hj⟩
  intro x
  refine ⟨hu x,gradient_of_values T.target (fun n => (h (σ n)).1) P hu x,?_⟩
  exact second_jacobian_limit T.reference (f:=f ∘ σ) (p:=p ∘ σ) ht' hc' hu
    (fun n => ⟨(h (σ n)).1,(h (σ n)).2.2.1⟩) P hF x

#print axioms joint_limit_II
end Expo
end PolarVolumes.LocalLift