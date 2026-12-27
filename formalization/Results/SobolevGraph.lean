import Results.SobolevDiv
import Results.SobolevEnergy
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix
variable {K s : Set Plane} (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (hs : IsOpen s)
  (hK : s ∩ sector T q₀ ⊆ K)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (hk : IsCompact K) (W : Plane → (Plane →L[ℝ] ℝ) →L[ℝ] E) (hw : Continuous W)
  (S M : Plane → Matrix (Fin 2) (Fin 2) ℝ)
  (he : ∀ u : tests, ∀ᵐ q ∂volume.restrict (s ∩ sector T q₀),
    RegularAt T q₀ S M u.val u.val q ∧ qPair M u.val u.val q = ‖W q (fderiv ℝ u.val q)‖^2)
  {a : ℝ} (ha : 0 < a)
  (hel : ∀ z ∈ domain T q₀ s, ∀ v : Idx → ℝ,
    a * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((block (L z) (S (y z)))⁻¹ *ᵥ v))

def inverseBlock (S : Plane → Matrix (Fin 2) (Fin 2) ℝ) (z : Z) :=
  (block (L z) (S (y z)))⁻¹

def StrongLift (V : Set Z) (C : Z → Matrix Idx Idx ℝ) (v G : Scalar V)
    (u : ℕ → Z → ℝ) : Prop :=
  ∃ (g : Idx → Scalar V) (m r : ℕ → Scalar V) (d : Idx → ℕ → Scalar V),
    WeakFirst v g ∧ WeakDiv C g G ∧
    (∀ n, ContDiff ℝ ∞ (u n)) ∧
    (∀ n, ⇑(m n) =ᵐ[volume.restrict V] u n) ∧ Tendsto m atTop (𝓝 v) ∧
    (∀ n, ⇑(r n) =ᵐ[volume.restrict V] divergence C (u n)) ∧ Tendsto r atTop (𝓝 G) ∧
    (∀ i n, ⇑(d i n) =ᵐ[volume.restrict V] fun z => realGrad (u n) z i) ∧
    ∀ i, Tendsto (d i) atTop (𝓝 (g i))

theorem pull_test (u : tests) :
    ⇑(pull T q₀ hs hK (A hk u)) =ᵐ[volume.restrict (domain T q₀ s)] u.val ∘ liftPoint T q₀ :=
  (pull_value T q₀ hs hK _).trans (pull_ae T q₀ hs hK
    (realize_ae hk tests.subtype (fun a => (tests_smooth a).continuous) u))

include he ha hel in
theorem energy_h1 (x : space hk W hw) :
    ∃ g : Idx → Scalar (domain T q₀ s), WeakFirst (pull T q₀ hs hK (J hk W hw x)) g := by
  obtain ⟨f,hf,hf'⟩ := mem_closure_iff_seq_limit.mp (dense (A hk) (derivL W hk hw) x)
  choose u hu using hf
  have h : Tendsto (fun n => test (A hk) (derivL W hk hw) (u n)) atTop (𝓝 x) :=
    hf'.congr' (Eventually.of_forall fun n => (hu n).symm)
  choose d g hg using grad_limit T q₀ hs hK hk W hw S M he ha hel u x h
  have hm : Tendsto (fun n => pull T q₀ hs hK (A hk (u n))) atTop
      (𝓝 (pull T q₀ hs hK (J hk W hw x))) :=
    ((pull T q₀ hs hK).continuous.tendsto _).comp (((J hk W hw).continuous.tendsto _).comp h)
  exact ⟨g,weak_first (domain_open T q₀ hs)
    (u:=fun n => (u n).val ∘ liftPoint T q₀)
    (fun n => (tests_smooth (u n)).comp (lift_smooth T q₀)) hm
    (fun n => pull_test T q₀ hs hK hk (u n)) (d:=d) (fun i => (hg i).2) (fun i => (hg i).1)⟩

include he ha hel in
theorem graph_lift {D : tests → Model.L K ℝ} (hp : PolynomialApproximation hk W hw D)
    (hc : SmoothCoeff (domain T q₀ s) (inverseBlock S))
    (hop : ∀ u : tests, ∀ᵐ z ∂volume.restrict (domain T q₀ s),
      D u (liftPoint T q₀ z) = divergence (inverseBlock S) (u.val ∘ liftPoint T q₀) z)
    {x : space hk W hw} {G : Model.L K ℝ} (hx : WeakGraph hk W hw x G) :
    ∃ p : ℕ → poly,
      Tendsto (fun n => test (A hk) (derivL W hk hw) (incl (p n))) atTop (𝓝 x) ∧
      Tendsto (fun n => massMap hk (p n)) atTop (𝓝 (J hk W hw x)) ∧
      Tendsto (fun n => D (incl (p n))) atTop (𝓝 G) ∧
      StrongLift (domain T q₀ s) (inverseBlock S) (pull T q₀ hs hK (J hk W hw x))
        (pull T q₀ hs hK G) (fun n => (p n).val ∘ liftPoint T q₀) := by
  obtain ⟨p,hx',hm,hr⟩ := hp x G hx
  let u (n : ℕ) := incl (p n)
  let f (n : ℕ) := (p n).val ∘ liftPoint T q₀
  let P := pull T q₀ hs hK
  have hsm (n : ℕ) : ContDiff ℝ ∞ (f n) :=
    (tests_smooth (u n)).comp (lift_smooth T q₀)
  choose d g hg using grad_limit T q₀ hs hK hk W hw S M he ha hel u x hx'
  have h₁ : Tendsto (fun n => P (massMap hk (p n))) atTop (𝓝 (P (J hk W hw x))) :=
    (P.continuous.tendsto _).comp hm
  have h₂ : Tendsto (fun n => P (D (u n))) atTop (𝓝 (P G)) := (P.continuous.tendsto _).comp hr
  have hm' (n) : ⇑(P (massMap hk (p n))) =ᵐ[volume.restrict (domain T q₀ s)] f n :=
    pull_test T q₀ hs hK hk (u n)
  have hr' (n) : ⇑(P (D (u n))) =ᵐ[volume.restrict (domain T q₀ s)]
      divergence (inverseBlock S) (f n) := (pull_value T q₀ hs hK _).trans (hop (u n))
  have hd (i) := (hg i).2
  have hde (i) := (hg i).1
  exact ⟨p,hx',hm,hr,g,_,_,d,
    weak_first (domain_open T q₀ hs) hsm h₁ hm' hd hde,
    weak_div hc (domain_open T q₀ hs) hsm h₂ hr' hd hde,hsm,hm',h₁,hr',h₂,hde,hd⟩

#print axioms energy_h1
#print axioms graph_lift
end PolarVolumes.LocalLift.Sobolev