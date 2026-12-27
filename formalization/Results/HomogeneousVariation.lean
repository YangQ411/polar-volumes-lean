import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Banach
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
set_option maxHeartbeats 1200000
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A real coercive Dirichlet form defines an invertible map to the continuous dual. -/
theorem invertible {B : H →L[ℝ] H →L[ℝ] ℝ} (hB : IsCoercive B) :
    B.IsInvertible := by
  let e := hB.continuousLinearEquivOfBilin
  have he (u v : H) : ⟪e u,v⟫ = B u v :=
    hB.continuousLinearEquivOfBilin_apply u v
  have inj : Function.Injective B := by
    intro x y hxy
    apply e.injective
    apply ext_inner_right ℝ
    intro z
    rw [he,he,hxy]
  have surj : Function.Surjective B := by
    intro y
    refine ⟨e.symm ((toDual ℝ H).symm y),?_⟩
    apply ContinuousLinearMap.ext
    intro z
    rw [← he,e.apply_symm_apply,toDual_symm_apply]
  exact ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj),rfl⟩

/-- Variation in operator norm, keeping arbitrary ambient data fixed. -/
theorem variation (j : H →L[ℝ] X) (b : P → X →L[ℝ] H →L[ℝ] ℝ)
    (hc : IsCoercive ((b 0).comp j)) (hs : ContDiffAt ℝ 6 b 0) :
    ∃ K : P → X →L[ℝ] H, ContDiffAt ℝ 6 K 0 ∧
      (∀ᶠ h in 𝓝 (0:P), ∀ (u : X) (v : H), v = K h u ↔ ∀ y : H, b h (u+j v) y = 0) ∧
      (∀ n : ℕ, n ≤ 6 → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X,
        ‖iteratedFDeriv ℝ n (fun h => K h u) 0‖ ≤ C * ‖u‖) := by
  let B := fun h => (b h).comp j
  have hB : ContDiffAt ℝ 6 B 0 := hs.clm_comp contDiffAt_const
  have hI : (B 0).IsInvertible := invertible hc
  have hD : ContDiffAt ℝ 6 (fun h => (B h).inverse) 0 :=
    (hI.contDiffAt_map_inverse (n:=6)).comp _ hB
  let K := fun h => (B h).inverse.comp (-b h)
  have hK : ContDiffAt ℝ 6 K 0 := hD.clm_comp hs.neg
  refine ⟨K,hK,?_,?_⟩
  · filter_upwards [hB.continuousAt.tendsto.eventually hI.eventually_nhds] with h hh
    intro u v
    change v = (B h).inverse ((-b h) u) ↔ _
    rw [eq_comm,hh.inverse_apply_eq]
    constructor
    · intro he y
      have e := congrArg (fun l : H →L[ℝ] ℝ => l y) he
      change -(b h u y) = b h (j v) y at e
      rw [map_add,add_apply,← e,add_neg_cancel]
    intro he
    apply ContinuousLinearMap.ext
    intro y
    change -(b h u y) = b h (j v) y
    have ht := he y
    rw [map_add,add_apply] at ht
    linarith
  intro n hn
  refine ⟨‖iteratedFDeriv ℝ n K 0‖,norm_nonneg _,fun u => ?_⟩
  rw [mul_comm]
  exact norm_iteratedFDeriv_clm_apply_const hK (by exact_mod_cast hn)

#print axioms invertible
#print axioms variation

end PolarVolumes.LocalLift.Sobolev.Dirichlet
