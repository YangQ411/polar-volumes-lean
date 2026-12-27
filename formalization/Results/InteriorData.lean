import Results.InteriorEquation
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Mat4}

def Data (C : Z → Mat4) (B : Set Z) (a M : ℝ) (v G : Scalar V) : Prop :=
  ∃ (g : Idx → Scalar V) (H : Idx → Idx → Scalar V),
    WeakFirst v g ∧ WeakDiv C g G ∧
    (∀ i, (∫ z in B, (g i z)^2) ≤ M * (‖v‖^2 + ‖G‖^2)) ∧
    (∀ i j, a^2 * ‖H i j‖^2 ≤ M * (‖v‖^2 + ‖G‖^2)) ∧
    (∀ i j θ, Test V θ → tsupport θ ⊆ B →
      (∫ z in V, θ z * H i j z) = -(∫ z in V, part j θ z * g i z)) ∧
    ∀ᵐ z ∂volume.restrict V, z ∈ B →
      G z = secondOp C z (fun i => g i z) (Matrix.of fun i j => H i j z)

theorem interior_equation (ho : IsOpen V) (hC : SmoothCoeff V C) {a : ℝ} (ha : 0 < a)
    (hel : ∀ z ∈ V, ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    {x : Z} (hx : x ∈ V) :
    ∃ ρ M : ℝ, 0 < ρ ∧ Metric.closedBall x ρ ⊆ V ∧ 0 ≤ M ∧
      ∀ {v G : Scalar V} {u : ℕ → Z → ℝ}, StrongLift V C v G u →
        Data C (Metric.closedBall x ρ) a M v G := by
  obtain ⟨U,hU,hUV,χ,hχ,h1,η,hη,ρ,hρ,hi,hj⟩ := open_nested ho hx
  obtain ⟨M,hM,hm⟩ := graph_estimate hU hUV ho hC hχ h1 hη ha hel
  refine ⟨ρ,M,hρ,hi.trans hUV,hM,?_⟩
  intro v G u h
  obtain ⟨g,d,r,hg,hG,hu,hr,hr',hd,hd',hB,hS⟩ := hm h
  choose H s hs ht hb hw using hS
  refine ⟨g,H,hg,hG,?_,hb,fun i j θ hθ he => hw i j θ hθ (fun z hz => hj z (he hz)),?_⟩
  · intro i
    exact (integral_mono_measure (Measure.restrict_mono hi le_rfl)
      (Eventually.of_forall fun _ => sq_nonneg _)
      ((Lp.memLp (g i)).mono_measure (Measure.restrict_mono hUV le_rfl)).integrable_sq).trans (hB i)
  filter_upwards [strong_equation hC ho hu hr hr' hd hd' hs ht] with z hz
    using fun he => hz (hj z he)

variable {K s : Set Plane} (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (hs : IsOpen s)
  (hK : s ∩ sector T q₀ ⊆ K)

theorem LocalSolution.data {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} {r c : ℝ} {g m : Model.L K ℝ}
    {a : ℝ} (ha : 0 < a)
    (hel : ∀ z ∈ domain T q₀ s, ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (inverseBlock S z *ᵥ v))
    (hC : SmoothCoeff (domain T q₀ s) (inverseBlock S))
    (h : LocalSolution T q₀ hs hK S r c g m) :
    ∃ G : Scalar (domain T q₀ s),
      (∀ᵐ z ∂volume.restrict (domain T q₀ s),
        G z = g (liftPoint T q₀ z) + c - r * m (liftPoint T q₀ z)) ∧
      ∀ x ∈ domain T q₀ s, ∃ ρ M : ℝ, 0 < ρ ∧ Metric.closedBall x ρ ⊆ domain T q₀ s ∧
        0 ≤ M ∧ Data (inverseBlock S) (Metric.closedBall x ρ) a M (pull T q₀ hs hK m) G := by
  obtain ⟨G,u,hG,hu⟩ := h
  refine ⟨G,hG,?_⟩
  intro x hx
  obtain ⟨ρ,M,hρ,hi,hM,hm⟩ := interior_equation (domain_open T q₀ hs) hC ha hel hx
  exact ⟨ρ,M,hρ,hi,hM,hm hu⟩

#print axioms interior_equation
#print axioms LocalSolution.data
end PolarVolumes.LocalLift.Sobolev