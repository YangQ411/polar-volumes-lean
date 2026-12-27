import Results.TraceComparison
import Results.TracePenalty
import Results.PathFirst

noncomputable section
namespace PolarVolumes.Gap.Trace
open Area Filter Set Topology Transverse Transverse.Input
open scoped ContDiff Matrix
variable {φ ψ : Plane → ℝ} {p q : Plane → Plane} {K : Set Plane} {C O R M b : ℝ}

theorem primal_matrix (A : Primal K φ p) (hφ : ContDiff ℝ ∞ φ) (x : Plane) :
    hm φ x = LinearMap.toMatrix' (fderiv ℝ p x).toLinearMap := by
  ext i j
  change Hess φ x i j = fderiv ℝ p x (e j) i
  rw [Hess,show D i φ = fun a => p a i from funext (directional_D hφ A.directional i)]
  unfold D
  exact DFunLike.congr_fun
    ((hasFDerivAt_apply (𝕜 := ℝ) i (p x)).comp x (A.jac x).hasFDerivAt).fderiv _

theorem primal_positive (A : Primal K φ p) (hφ : ContDiff ℝ ∞ φ) : Positive φ := by
  intro x v hv
  have e : hm φ x *ᵥ v = fderiv ℝ p x v := by
    rw [primal_matrix A hφ]
    exact LinearMap.toMatrix'_mulVec _ _
  change 0 < v ⬝ᵥ (hm φ x *ᵥ v)
  rw [e,dotProduct_comm]
  simpa [dot,dotProduct,Fin.sum_univ_two] using A.positive x v hv

/-- Analytic inputs required by the interior estimate, including a preliminary
solution-dependent finite trace bound. -/
def TraceInput (φ ψ : Plane → ℝ) (C : ℝ) : Prop :=
  (∃ N : ℝ, ∀ x, lap φ ψ x ≤ N) ∧
    ∀ x, -C * lap φ ψ x ≤ lap φ (fun t => Real.log (lap φ ψ t)) x

def Estimate (φ ψ : Plane → ℝ) (B R : ℝ) : Prop :=
  0 < B ∧ ∀ x, ((hm φ x)⁻¹ * hm ψ x).trace ≤ B ∧
    (∀ v, (1/B) * Q ψ x v ≤ Q φ x v ∧ Q φ x v ≤ R*B * Q ψ x v) ∧
    ∀ v : Plane, v ≠ 0 → ∀ r : ℝ, hm φ x *ᵥ v = r • (hm ψ x *ᵥ v) → 1/B ≤ r ∧ r ≤ R*B

theorem controlled (T : Target K) (A : Primal K φ p) (B : Primal K ψ q)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hc : Control φ ψ p q b M R) (hC : 0 ≤ C) (h : TraceInput φ ψ C) :
    Estimate φ ψ (bound C (2*M)) (Real.exp (2*R)) := by
  have hp := primal_positive A hφ
  have hq := primal_positive B hψ
  have ho : ∀ x y, (φ x - ψ x) - (φ y - ψ y) ≤ 2*M := by
    intro x y
    linarith only [(abs_le.mp (hc.2 x).1).2,(abs_le.mp (hc.2 y).1).1]
  have ht := trace_bound hφ hp hψ hq A.growth T.inside h.1 ho hC h.2
  refine ⟨(lap_pos hφ hp hψ hq 0).trans_le (ht 0),?_⟩
  intro x
  have hd : determinant φ x / determinant ψ x ≤ Real.exp (2*R) := by
    rw [det_grad hφ A.directional A.jac,det_grad hψ B.directional B.jac]
    exact (hc.2 x).2.2
  exact ⟨(lap_eq_trace hφ hψ x).symm.trans_le (ht x),
    form_bounds hφ hp hψ hq (ht x) hd,
    fun _ hv _ he => eigen_bounds hφ hp hψ hq (ht x) hd hv he⟩

theorem first_path (T : PathData K ψ q) (hψ : ContDiff ℝ ∞ ψ) (hC : 0 ≤ C) :
    ∃ B R : ℝ, ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      t ∈ Icc (0:ℝ) 1 → Primal K f p → First ψ p q t c → Normalized f ψ q →
      ContDiff ℝ ∞ f → TraceInput f ψ C → Estimate f ψ B R := by
  obtain ⟨M,D,_,hc⟩ := T.first
  exact ⟨bound C (2*M), Real.exp (2*D), fun t c f p ht A he hn hf h =>
    controlled T.target A T.reference hf hψ (hc t c f p ht A he hn) hC h⟩

theorem second_path (T : PathData K ψ q) (hψ : ContDiff ℝ ∞ ψ) (hC : 0 ≤ C)
    {s : ℝ} (hs : 0 < s) :
    ∃ B R : ℝ, ∀ (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane),
      t ∈ Ico s 1 → Primal K f p → Equation f ψ p q t c → Normalized f ψ q →
      ContDiff ℝ ∞ f → TraceInput f ψ C → Estimate f ψ B R := by
  obtain ⟨M,D,hc⟩ := T.second s hs
  exact ⟨bound C (2*M), Real.exp (2*D), fun t c f p ht A he hn hf h =>
    controlled T.target A T.reference hf hψ (hc t c f p ht A he hn) hC h⟩

#print axioms first_path
#print axioms second_path
end PolarVolumes.Gap.Trace