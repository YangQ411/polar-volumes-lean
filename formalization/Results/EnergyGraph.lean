import Results.PathWeakInverse
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
namespace PolarVolumes.Linearization.Model
open Area MeasureTheory Set Filter Transverse WithLp
open scoped Topology ContDiff RealInnerProductSpace
variable {V H B : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

variable (A : V →ₗ[ℝ] H) (B₁ : V →ₗ[ℝ] B)

/-- Close the graph of mass and weighted derivative in the Hilbert direct sum.
The map A may identify ambient functions that agree on the polygon. -/
def graph : V →ₗ[ℝ] WithLp 2 (H × B) :=
  (WithLp.linearEquiv 2 ℝ (H × B)).symm.toLinearMap.comp (A.prod B₁)

abbrev graphSpace := (graph A B₁).range.topologicalClosure

def test : V →ₗ[ℝ] graphSpace A B₁ :=
  (graph A B₁).codRestrict _ fun u => subset_closure (show graph A B₁ u ∈
    ((graph A B₁).range : Set _) from ⟨u,rfl⟩)

def mass : graphSpace A B₁ →L[ℝ] H :=
  (fstL 2 ℝ H B).comp (graphSpace A B₁).subtypeL

abbrev core := (test A B₁).range

theorem dense : Dense ((core A B₁) : Set (graphSpace A B₁)) := by
  intro x
  apply closure_subtype.mpr
  refine closure_mono ?_ (show x.val ∈ closure ((graph A B₁).range : Set _) from x.property)
  rintro _ ⟨u,rfl⟩
  exact ⟨test A B₁ u,⟨u,rfl⟩,rfl⟩

theorem contractive (x : graphSpace A B₁) : ‖mass A B₁ x‖ ≤ ‖x‖ :=
  WithLp.norm_fst_le H x.val

theorem norm_test (u : V) : ‖test A B₁ u‖^2 = ‖A u‖^2 + ‖B₁ u‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 (graph A B₁ u)

theorem test_energy (u : V) (x : graphSpace A B₁) :
    energy (mass A B₁) (test A B₁ u) x = ⟪B₁ u,x.val.snd⟫ := by
  change ⟪graph A B₁ u,x.val⟫ - ⟪A u,x.val.fst⟫ = _
  rw [WithLp.prod_inner_apply]
  change ⟪A u,x.val.fst⟫ + ⟪B₁ u,x.val.snd⟫ - ⟪A u,x.val.fst⟫ = _
  ring

def liftTest : core A B₁ →ₗ[ℝ] V :=
  ((test A B₁).rangeRestrict.exists_rightInverse_of_surjective
    (test A B₁).range_rangeRestrict).choose

theorem lift_test (u : core A B₁) : test A B₁ (liftTest A B₁ u) = u.val :=
  congrArg Subtype.val (DFunLike.congr_fun
    ((test A B₁).rangeRestrict.exists_rightInverse_of_surjective
      (test A B₁).range_rangeRestrict).choose_spec u)

theorem norm_lift (u : core A B₁) : ‖B₁ (liftTest A B₁ u)‖^2 ≤ ‖u‖^2 := by
  have h := norm_test A B₁ (liftTest A B₁ u)
  rw [lift_test] at h
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) h.ge

theorem mass_lift (u : core A B₁) : A (liftTest A B₁ u) = mass A B₁ u.val :=
  congrArg (mass A B₁) (lift_test A B₁ u)

#print axioms test_energy
#print axioms norm_lift
end PolarVolumes.Linearization.Model
