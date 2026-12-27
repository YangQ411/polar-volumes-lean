import Results.CAtlasHomogeneous
import Results.CAtlasSum
import Results.CAtlasCoercive
import Results.CWeakRemainder
import Results.NormalizeSolve
noncomputable section
namespace PolarVolumes.Schauder.Newton.Affine
open PolarVolumes.LocalLift PolarVolumes.LocalLift.Sobolev
open PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter Matrix Metric
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 14000
set_option synthInstance.maxHeartbeats 280000

variable {D : Set Z} {a : Z → Block} {S : M} {ρ : ℝ} {x₀ : E} {α r : ℝ}

lemma product_estimate {A B x y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    A*x+B*y ≤ (A+B)*(x+y) := by
  nlinarith only [mul_nonneg ha hy, mul_nonneg hb hx]

theorem weak_jet (ha : 0 < α) (hl : α < 1) (hD : IsOpen D) (hc : SmoothCoeff D a)
    (hs : S.PosDef) (hρ : 0 < ρ) (hi : MapsTo (F x₀ S ρ) (closure (Dball 8)) D)
    (hsft : 4 * |ρ^2 * r| < 1/2)
    (hM : ∀ z ∈ Dball 8, ∀ i j, |scaled a x₀ S ρ z i j| ≤ 2)
    (hel : ∀ z ∈ Dball 8, ∀ v : Idx → ℝ, (1/2:ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (scaled a x₀ S ρ z *ᵥ v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {x G : Scalar D} {u : ℕ → Z → ℝ} {g : Idx → Scalar D}
      {source v : E → ℝ} {N d : ℝ}, 0 ≤ N → WeakDiv a g G →
      ApproxJet D u (⇑x) (fun i => ⇑(g i)) →
      (∀ᵐ z ∂volume.restrict D, G z + r * x z = source (fourEquiv z) + d) →
      Jet univ α N v →
      (∀ y ∈ ball (0:E) (1/8), lap v y +
        compose (adjusted (transfer a) x₀ S) r f0 f1 f2 (shrink ρ y) (entries v y) =
        ρ^2 * (source (T x₀ S ρ y) + d)) →
      ∃ f : Z → ℝ, Jet (F x₀ S ρ '' Dball 5) α (B*(‖x‖+N)) f ∧
        f =ᵐ[volume.restrict (F x₀ S ρ '' Dball 5)] ⇑x := by
  obtain ⟨A,hA,hh⟩ := homogeneous_jet ha hl (scaled_smooth hc (hi.mono_left subset_closure)) hM hel hsft
  let P := affineFactor α ‖fourEquiv.toContinuousLinearMap‖
  let Q := affineFactor α ‖DF S⁻¹ ρ⁻¹‖
  have hp : 0 ≤ P := by unfold P affineFactor; positivity
  have hq : 0 ≤ Q := by unfold Q affineFactor; positivity
  let J := Real.sqrt ((ρ^4*S.det)⁻¹)
  let L := Real.sqrt (volume.real (Dball 8))
  have hj : 0 ≤ J := Real.sqrt_nonneg _
  have hl' : 0 ≤ L := Real.sqrt_nonneg _
  let B := A*(J+L)+P
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B*Q,mul_nonneg hb hq,?_⟩
  intro x G u g source v N d hn h hu hG hv he
  have hV : ∀ z ∈ Dball 8, fourEquiv z ∈ ball (0:E) (1/8) := by
    unfold Dball
    norm_num
  obtain ⟨R,w,l,hR,happ,_,hE,hB⟩ :=
    bridge ha (Dopen 8) (Dcompact 8) hV hD hc hs hρ hi h hu hG hv he
  obtain ⟨f,hf,hm⟩ := hh R (canon happ hR.mass hR.grad) hE
  have hv' := particular_jet (V:=Dball 5) hv ha hn
  let b := f + v ∘ fourEquiv
  have h1 : Jet (Dball 5) α (A*‖R none‖ + N*P) b := hf.plus hv' (Dopen 5)
  have h2 : b =ᵐ[volume.restrict (Dball 5)] ⇑x ∘ F x₀ S ρ := by
    filter_upwards [hm,ae_mono (Measure.restrict_mono (Dsub (show 5 < 8 by decide)) le_rfl)
      hR.mass] with z hz hz'
    change f z + v (fourEquiv z) = x (F x₀ S ρ z)
    rw [hz,hz',sub_add_cancel]
  have h3 : A*‖R none‖ + N*P ≤ B*(‖x‖+N) := by
    have t := mul_le_mul_of_nonneg_left (hB.trans (product_estimate hj hl' (norm_nonneg x) hn)) hA
    have m := mul_nonneg hp (norm_nonneg x)
    unfold B
    change A*‖R none‖ ≤ A*((J+L)*(‖x‖+N)) at t
    linarith only [t,m]
  have h4 : Jet (Dball 5) α (B*(‖x‖+N)) b :=
    h1.local_eq Subset.rfl (Dopen 5) (fun _ _ => rfl) h3
  obtain ⟨h5,h6⟩ := reverse_jet hs hρ (Dopen 5) ha (by positivity) h4 h2
  rw [mul_right_comm B Q]
  exact ⟨_,h5,h6⟩

#print axioms weak_jet
end PolarVolumes.Schauder.Newton.Affine
