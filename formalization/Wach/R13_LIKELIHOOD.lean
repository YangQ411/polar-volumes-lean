import Wach.R13_STATISTICAL_OPEN
import Wach.Graph
import Wach.Quotient

noncomputable section
namespace Wach
variable {K : Type*} [Field K] {n : ℕ} [NeZero n]

namespace Frame
variable (P : Frame K n)

theorem graph_model (hn : 3 ≤ n) (hi : P.Incident) (hk : ∀ i, P.k i ≠ 0)
    (x : Pt K) (p : Fin n → K) :
    P.Graph x p ↔ P.Valid x ∧ P.modelOpen p ∧ P.bary p = x := by
  rw [P.graph_iff]
  constructor
  · rintro ⟨hx,rfl⟩
    exact ⟨hx,P.model_point hk x hx,P.precision hn hi x hx.2⟩
  · rintro ⟨hx,hp,rfl⟩
    exact ⟨hx,(P.closure_inverse hn hi p hp.1 hx.2).symm⟩

/-- Ambient variations solve the first-order equations of the graph.
Every direction in the two free coordinates has exactly one lift. -/
theorem full_tangent (hn : 3 ≤ n) (hi : P.Incident) (x : Pt K) (p : Fin n → K)
    (h : P.Graph x p) (d : Pt K) :
    ∃! v : Fin n → K, P.GraphTangent x p d v ∧ total v = 0 ∧ P.bary v = d := by
  refine ⟨P.dp x d, ⟨(P.graph_tangent h d _).mpr rfl,
    normalizedDot_sum _ _, P.differential_precision hn hi x d h.1.2⟩, ?_⟩
  exact fun v hv => (P.graph_tangent h d v).mp hv.1

theorem regular_coefficients (hn : 3 ≤ n) (hi : P.Incident) (hk : ∀ i, P.k i ≠ 0)
    (u : Fin n → K) (d : Pt K) :
    P.modelCoefficient u d ∈ P.modelRing ∧ P.parameterCoefficient u d ∈ P.parameterRing := by
  rw [P.rings_eq hn hi,P.coefficient_eq hn hk]
  exact ⟨P.reg_weight hn hk u d,P.reg_weight hn hk u d⟩

end Frame

theorem R13_LIKELIHOOD (P : Frame K n) (hn : 3 ≤ n) (hi : P.Incident)
    (hk : ∀ i, P.k i ≠ 0) (u : Fin n → K) :
    (∀ a b : Fin n → K, (∀ i, a i ≠ 0) → total a ≠ 0 →
      score u (normalized a) (normalizedDot a b) = homogeneousScore u a b ∧
      ∀ t dt : K, t ≠ 0 →
        homogeneousScore u (fun i => t*a i) (fun i => t*b i + dt*a i) =
          homogeneousScore u a b) ∧
    (∀ x p, P.Graph x p ↔ P.Valid x ∧ P.modelOpen p ∧ P.bary p = x) ∧
    (∀ x p, P.Graph x p →
      (∀ d v, P.GraphTangent x p d v ↔ v = P.dp x d) ∧
      (∀ d, ∃! v, P.GraphTangent x p d v ∧ total v = 0 ∧ P.bary v = d) ∧
      ((∀ d v, P.GraphTangent x p d v → score u p v = 0) ↔
        ∀ d, score u (P.prob x) (P.dp x d) = 0)) ∧
    P.modelRing = P.parameterRing ∧
    (∀ d, P.modelCoefficient u d ∈ P.modelRing ∧ P.parameterCoefficient u d ∈ P.parameterRing) ∧
    P.modelCoefficient u = P.parameterCoefficient u ∧
    ∀ z : P.U,
      Nonempty (ScoreQuotient P.modelRing z (P.modelCoefficient u) ≃ₐ[K]
        ScoreQuotient P.parameterRing z (P.parameterCoefficient u)) ∧
      Module.finrank K (ScoreQuotient P.modelRing z (P.modelCoefficient u)) =
        Module.finrank K (ScoreQuotient P.parameterRing z (P.parameterCoefficient u)) :=
  ⟨fun a b ha ht => ⟨score_normalize u a b ha ht,
      fun t dt hz => homogeneous_rescale u a b t dt ha ht hz⟩,
    P.graph_model hn hi hk,
    fun x p h => ⟨P.graph_tangent h,P.full_tangent hn hi x p h,P.graph_score h u⟩,
    P.rings_eq hn hi,P.regular_coefficients hn hi hk u,P.coefficient_eq hn hk u,
    fun z => quotient_transport _ _ z _ _ (P.rings_eq hn hi) (P.coefficient_eq hn hk u)⟩

end Wach
