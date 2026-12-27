import Wach.R13_PRECISION
import Wach.Scores

noncomputable section
namespace Wach.Frame
variable {K : Type*} [Field K] {n : ℕ} [NeZero n] (P : Frame K n)

/-- Defining equations of the graph, with all denominators inverted. -/
def Graph (x : Pt K) (p : Fin n → K) : Prop :=
  P.Valid x ∧ ∀ i, P.A x * p i = P.Ai x i

def pack (a b : K) : DualNumber K := (a,b)

/-- First-order graph equations obtained by evaluating A p − Ai in dual numbers. -/
def GraphTangent (x : Pt K) (p : Fin n → K) (d : Pt K) (v : Fin n → K) : Prop :=
  ∀ i, P.dual.A (jet x d) * pack (p i) (v i) = P.dual.Ai (jet x d) i

theorem graph_iff {x : Pt K} {p : Fin n → K} :
    P.Graph x p ↔ P.Valid x ∧ p = P.prob x := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h,funext fun i => ?_⟩
    exact (eq_div_iff h.2).mpr ((mul_comm ..).trans (e i))
  · rintro ⟨h,rfl⟩
    refine ⟨h,fun i => ?_⟩
    rw [prob,mul_comm,div_mul_cancel₀ _ h.2]

theorem graph_tangent {x : Pt K} {p : Fin n → K} (h : P.Graph x p)
    (d : Pt K) (v : Fin n → K) :
    P.GraphTangent x p d v ↔ v = P.dp x d := by
  have hx := h.1.2
  have eq (i : Fin n) :
      P.A x * v i + P.dA x d * p i = P.dAi x d i ↔ v i = P.dp x d i := by
    rw [(P.graph_iff.mp h).2,prob,dp,normalizedDot,quotientDot,← P.dA_sum]
    change P.A x * v i + P.dA x d * (P.Ai x i / P.A x) = P.dAi x d i ↔
      v i = (P.dAi x d i * P.A x - P.Ai x i * P.dA x d) / P.A x ^ 2
    field_simp
    exact eq_sub_iff_add_eq.symm
  constructor
  · intro hT
    ext i
    apply (eq i).mp
    have g := congrArg TrivSqZeroExt.snd (hT i)
    rw [DualNumber.snd_mul,P.dual_A] at g
    exact g
  · intro he i
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul,P.dual_A,P.dual_Ai]
      exact h.2 i
    · rw [DualNumber.snd_mul,P.dual_A]
      exact (eq i).mpr (congrFun he i)

theorem graph_score {x : Pt K} {p : Fin n → K} (h : P.Graph x p)
    (u : Fin n → K) :
    (∀ d v, P.GraphTangent x p d v → score u p v = 0) ↔
      ∀ d, score u (P.prob x) (P.dp x d) = 0 := by
  have hp := (P.graph_iff.mp h).2
  subst p
  constructor
  · exact fun e d => e d _ ((P.graph_tangent h d _).mpr rfl)
  · intro e d v hv
    rw [(P.graph_tangent h d v).mp hv]
    exact e d

end Wach.Frame
