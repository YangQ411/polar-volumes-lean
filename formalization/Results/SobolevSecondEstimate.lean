import Results.SobolevSecondBound
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Matrix Idx Idx ℝ} {u θ : Z → ℝ}
variable {χ : Z → ℝ}

def jet (C : Z → Mat4) (u : Z → ℝ) (z : Z) : Data4 := (realGrad u z,divergence C u z)

lemma jet_integrable (h : ∀ k, MemLp (part k u) 2 (volume.restrict V))
    (hf : MemLp (divergence C u) 2 (volume.restrict V)) :
    IntegrableOn (fun z => sqData (jet C u z)) V := by
  have hi := integrable_finsetSum Finset.univ (fun k _ => (h k).integrable_sq)
  simp only [pow_two] at hi
  exact hi.add hf.integrable_sq

lemma cutoff_mem (ho : IsOpen V) (hχ : Test V χ) (hu : ContDiff ℝ ∞ u) (i j : Idx) :
    MemLp (fun z => χ z * part j (part i u) z) 2 (volume.restrict V) := by
  apply hχ.mem _ ho
  exact fun z _ => (part_smooth (part_smooth hu.contDiffAt i) j).continuousAt.continuousWithinAt

theorem second_estimate (ho : IsOpen V) (hC : SmoothCoeff V C) (hχ : Test V χ)
    {a : ℝ} (ha : 0 < a) (hel : ∀ z ∈ V, ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (i : Idx) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : Z → ℝ), ContDiff ℝ ∞ u →
      (∀ k, MemLp (part k u) 2 (volume.restrict V)) →
      MemLp (divergence C u) 2 (volume.restrict V) →
      ∀ j : Idx, a^2 * (∫ z in V, (χ z * part j (part i u) z)^2) ≤
        B * (∫ z in V, sqData (jet C u z)) := by
  obtain ⟨B,hB,hb⟩ := rem_bound hC hχ a i
  refine ⟨B,hB,?_⟩
  intro u hu hd hf j
  obtain ⟨hr,he⟩ := residual_identity hC ho hu (test_cut hχ hu i) i
  have hl := ((cutoff_mem ho hχ hu i j).integrable_sq).const_mul (a^2)
  have h1 := hr.const_mul (2*a)
  have h2 := (jet_integrable hd hf).const_mul B
  have hb' (z : Z) (d : Data4) : remTerm i C χ a z d ≤ B * sqData d := by
    by_cases hz : z ∈ tsupport χ
    · exact hb z hz d
    have h : Test (tsupport χ) χ := ⟨hχ.smooth,hχ.compact,Subset.rfl⟩
    have hd' : realGrad χ z = 0 := funext fun j => (h.partial j).zero z hz
    have hp : 0 ≤ sqData d := by
      by_cases he' : d = 0
      · simp [sqData,he']
      exact (sqData_pos he').le
    simpa [remTerm,cross,correction,errorTerm,h.zero z hz,hd'] using mul_nonneg hB hp
  have hle := integral_mono_ae hl (h1.add h2) (by
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
    change _ ≤ 2*a*residual i C u (cutoffTest χ u i) z + B * sqData (jet C u z)
    rw [point_identity hC hu hχ i hz]
    exact (complete_square ha (hel z hz) (χ z • realGrad (part i u) z)
      (cross i χ z (jet C u z)) (correction i C χ z (jet C u z)) j).trans
      (add_le_add le_rfl (hb' z _)))
  simp only [Pi.add_apply] at hle
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul,integral_const_mul,he,mul_zero,
    zero_add] at hle
  exact hle

#print axioms second_estimate
end PolarVolumes.LocalLift.Sobolev