import Results.CPathLift
import Results.HomogeneousBridge
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix
open Transverse Input Sublevel
open PentagonToric (Vec)
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 7000


variable {K s : Set Plane}

def WeakLocalSolution (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (hs : IsOpen s)
    (hK : s ∩ sector T q₀ ⊆ K) (S : Plane → Mat₂)
    (r d : ℝ) (g m : Model.L K ℝ) : Prop :=
  ∃ (G : Scalar (domain T q₀ s)) (u : ℕ → Z → ℝ) (p : Idx → Scalar (domain T q₀ s)),
    (∀ᵐ z ∂volume.restrict (domain T q₀ s),
      G z = g (liftPoint T q₀ z) + d - r * m (liftPoint T q₀ z)) ∧
    Dirichlet.ApproxJet (domain T q₀ s) u (⇑(pull T q₀ hs hK m)) (fun i => ⇑(p i)) ∧
    WeakFirst (pull T q₀ hs hK m) p ∧ WeakDiv (inverseBlock S) p G

def WeakChartLift (U : Barrier K) (r d : ℝ) (g m : Model.L K ℝ) : Prop :=
  ∀ (T : Plane ≃ₗ[ℝ] Plane) (q₀ : Plane) (s : Set Plane) (S : Plane → Mat₂)
    (hs : IsOpen s) (hK : s ∩ sector T q₀ ⊆ K), K ∩ s ⊆ sector T q₀ →
    (∀ q ∈ s ∩ sector T q₀, q ∈ interior K →
      dualMatrix U.g q = (linearPart T)ᵀ *
        ((Matrix.diagonal (corner T q₀ q))⁻¹ + S (corner T q₀ q)) * linearPart T) →
    IsCompact (closure (domain T q₀ s)) →
    ∀ a : ℝ, 0 < a →
    (∀ w ∈ domain T q₀ s, ∀ v : Idx → ℝ,
      a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (inverseBlock S w *ᵥ v)) →
    SmoothCoeff (closure (domain T q₀ s)) (inverseBlock S) →
    WeakLocalSolution T q₀ hs hK S r d g m

def AllWeakChartLifts (U : Barrier K) (r : ℝ) (hk : IsCompact K)
    (W : Plane → DualPlane →L[ℝ] ℂ) (hw : Continuous W) : Prop :=
  let j := J hk W hw
  let e := unitTest hk W hw
  ∀ (x : space hk W hw) (g : Model.L K ℝ) (d : ℝ),
    (∀ Y, -energy j x Y + r * ⟪j x,j Y⟫ - d * ⟪j e,j Y⟫ = ⟪g,j Y⟫) →
    WeakChartLift U r d g (j x)

theorem LocalSolution.weak {T : Plane ≃ₗ[ℝ] Plane} {q₀ : Plane} {hs : IsOpen s}
    {hK : s ∩ sector T q₀ ⊆ K} {S : Plane → Mat₂} {r d : ℝ} {g m : Model.L K ℝ}
    (h : LocalSolution T q₀ hs hK S r d g m) : WeakLocalSolution T q₀ hs hK S r d g m := by
  obtain ⟨G,u,he,hu⟩ := h
  obtain ⟨p,hp,hd,ha⟩ := Dirichlet.strong_approx hu
  exact ⟨G,_,p,he,ha,hp,hd⟩

theorem ChartLift.weak {U : Barrier K} {r d : ℝ} {g m : Model.L K ℝ}
    (h : ChartLift U r d g m) : WeakChartLift U r d g m := by
  intro T q₀ s S hs hK _ hN _ a ha hel hc
  exact (h T q₀ s S hs hK hN a ha hel (fun z hz => hc z (subset_closure hz))).weak

theorem AllChartLifts.weak {U : Barrier K} {r : ℝ} {hk : IsCompact K}
    {W : Plane → DualPlane →L[ℝ] ℂ} {hw : Continuous W}
    (h : AllChartLifts U r hk W hw) : AllWeakChartLifts U r hk W hw := by
  intro x g d hx
  exact (h x g d hx).weak

#print axioms LocalSolution.weak
#print axioms ChartLift.weak
#print axioms AllChartLifts.weak
end PolarVolumes.LocalLift.Sobolev
