import Results.SobolevGraph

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

def source (hk : IsCompact K) (g m : Model.L K ℝ) (r c : ℝ) : Model.L K ℝ :=
  g + c • A hk one - r • m

theorem source_value (g m : Model.L K ℝ) (r c : ℝ) :
    ∀ᵐ z ∂volume.restrict (domain T q₀ s),
      pull T q₀ hs hK (source hk g m r c) z =
        g (liftPoint T q₀ z) + c - r * m (liftPoint T q₀ z) := by
  have h₁ : ⇑(A hk one) =ᵐ[volume.restrict K] fun _ => 1 :=
    realize_ae hk tests.subtype (fun u => (tests_smooth u).continuous) one
  refine (pull_value T q₀ hs hK _).trans (pull_ae T q₀ hs hK
    (P:=fun q => source hk g m r c q = g q + c - r * m q) ?_)
  filter_upwards [Lp.coeFn_sub (g + c • A hk one) (r • m),
    Lp.coeFn_add g (c • A hk one),Lp.coeFn_smul c (A hk one),Lp.coeFn_smul r m,h₁]
    with q hq h₁ h₂ h₃ h₄
  simp only [source,hq,Pi.sub_apply,h₁,Pi.add_apply,h₂,h₃,Pi.smul_apply,h₄,smul_eq_mul,mul_one]

theorem weak_source {x : space hk W hw} {g : Model.L K ℝ} {r c : ℝ}
    (hx : ∀ y, -energy (J hk W hw) x y + r * ⟪J hk W hw x,J hk W hw y⟫ -
      c * ⟪J hk W hw (unitTest hk W hw),J hk W hw y⟫ = ⟪g,J hk W hw y⟫) :
    WeakGraph hk W hw x (source hk g (J hk W hw x) r c) := by
  intro u
  have h := hx (test (A hk) (derivL W hk hw) u)
  change -energy _ _ _ + r * ⟪J hk W hw x,A hk u⟫ - c * ⟪A hk one,A hk u⟫ =
    ⟪g,A hk u⟫ at h
  rw [source,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [h]

def LocalSolution (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (hs : IsOpen s)
    (hK : s ∩ sector T q₀ ⊆ K) (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (r c : ℝ) (g m : Model.L K ℝ) : Prop :=
  ∃ (G : Scalar (domain T q₀ s)) (u : ℕ → poly),
    (∀ᵐ z ∂volume.restrict (domain T q₀ s),
      G z = g (liftPoint T q₀ z) + c - r * m (liftPoint T q₀ z)) ∧
    StrongLift (domain T q₀ s) (inverseBlock S) (pull T q₀ hs hK m)
      G (fun n => (u n).val ∘ liftPoint T q₀)

include he ha hel in
theorem source_lift {D : tests → Model.L K ℝ} (hp : PolynomialApproximation hk W hw D)
    (hc : SmoothCoeff (domain T q₀ s) (inverseBlock S))
    (hop : ∀ u : tests, ∀ᵐ z ∂volume.restrict (domain T q₀ s),
      D u (liftPoint T q₀ z) = divergence (inverseBlock S) (u.val ∘ liftPoint T q₀) z)
    {x : space hk W hw} {g : Model.L K ℝ} {r c : ℝ}
    (hx : ∀ y, -energy (J hk W hw) x y + r * ⟪J hk W hw x,J hk W hw y⟫ -
      c * ⟪J hk W hw (unitTest hk W hw),J hk W hw y⟫ = ⟪g,J hk W hw y⟫) :
    LocalSolution T q₀ hs hK S r c g (J hk W hw x) := by
  obtain ⟨u,_,_,_,hu⟩ := graph_lift T q₀ hs hK hk W hw S M he ha hel hp hc hop
    (weak_source hk W hw hx)
  exact ⟨_,u,source_value T q₀ hs hK hk _ _ _ _,hu⟩

#print axioms source_value
#print axioms weak_source
#print axioms source_lift
end PolarVolumes.LocalLift.Sobolev