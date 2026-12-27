import Results.SobolevSecondStrong
import Results.SobolevSource
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Matrix Idx Idx ℝ} {u θ : Z → ℝ}

theorem cutoff_at (ho : IsOpen V) {x : Z} (hx : x ∈ V) :
    ∃ χ, Test V χ ∧ ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ V ∧
      ∀ z ∈ Metric.closedBall x r, χ z = 1 := by
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r/2,r,by positivity,by linarith⟩
  refine ⟨χ,⟨χ.contDiff,χ.hasCompactSupport,?_⟩,χ.rIn,χ.rIn_pos,?_,
    fun _ hz => χ.one_of_mem_closedBall hz⟩
  · rw [χ.tsupport_eq]
    exact hr'
  exact (Metric.closedBall_subset_closedBall χ.rIn_lt_rOut.le).trans hr'

def InteriorH2 (C : Z → Mat4) (v G : Scalar V) (u : ℕ → Z → ℝ) (a : ℝ) : Prop :=
  ∃ g : Idx → Scalar V, WeakFirst v g ∧ WeakDiv C g G ∧
    ∀ x ∈ V, ∃ χ, Test V χ ∧ ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ V ∧
      (∀ z ∈ Metric.closedBall x r, χ z = 1) ∧
      ∀ i, ∃ B : ℝ, 0 ≤ B ∧ ∀ j, LocalSecond χ i j (g i) G g u a B

theorem StrongLift.interiorH2 (ho : IsOpen V) (hC : SmoothCoeff V C) {a : ℝ} (ha : 0 < a)
    (hel : ∀ z ∈ V, ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    {v G : Scalar V} {u : ℕ → Z → ℝ} (h : StrongLift V C v G u) :
    InteriorH2 C v G u a := by
  obtain ⟨g,m,r,d,hg,hG,hu,_,_,hr,hr',hd,hd'⟩ := h
  refine ⟨g,hg,hG,?_⟩
  intro x hx
  obtain ⟨χ,hχ,ρ,hρ,hi,h1⟩ := cutoff_at ho hx
  refine ⟨χ,hχ,ρ,hρ,hi,h1,?_⟩
  intro i
  obtain ⟨B,hB,hb⟩ := strong_second ho hC hχ ha hel i
  exact ⟨B,hB,hb hu hr hr' hd hd'⟩

variable {K s : Set Plane} (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (hs : IsOpen s)
  (hK : s ∩ sector T q₀ ⊆ K)


theorem LocalSolution.interiorH2 {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} {r c : ℝ} {g m : Model.L K ℝ}
    {a : ℝ} (ha : 0 < a)
    (hel : ∀ z ∈ domain T q₀ s, ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (inverseBlock S z *ᵥ v))
    (hC : SmoothCoeff (domain T q₀ s) (inverseBlock S))
    (h : LocalSolution T q₀ hs hK S r c g m) :
    ∃ (G : Scalar (domain T q₀ s)) (u : ℕ → poly),
      (∀ᵐ z ∂volume.restrict (domain T q₀ s),
        G z = g (liftPoint T q₀ z) + c - r * m (liftPoint T q₀ z)) ∧
      InteriorH2 (inverseBlock S) (pull T q₀ hs hK m) G (fun n => (u n).val ∘ liftPoint T q₀) a := by
  obtain ⟨G,u,hG,hu⟩ := h
  exact ⟨G,u,hG,hu.interiorH2 (domain_open T q₀ hs) hC ha hel⟩

#print axioms StrongLift.interiorH2
#print axioms LocalSolution.interiorH2
end PolarVolumes.LocalLift.Sobolev