import Results.GCalabiBounds
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 480000


namespace PathCompact
open Expo OpenPath Schauder
variable {V : Set Z4} {φ ρ : Z4 → ℝ} {f : ℕ → Z4 → ℝ} {t c : ℕ → ℝ}
    {m C t₀ c₀ : ℝ}


theorem local_bounds_II
    (hl : UniformLipII)
    (hV : IsOpen V) (hm : 0 < m) (hC : 0 < C)
    (hφ : ∀ y ∈ V, ContDiffAt ℝ ∞ φ y ∧ ContDiffAt ℝ ∞ ρ y ∧
      0 < determinant (complexHess φ y))
    (ht : ∀ n, t n ∈ Icc (0:ℝ) 1)
    (he : ∀ n, ∀ y ∈ V, let H := complexHess (f n) y
      ContDiffAt ℝ ∞ (f n) y ∧ |f n y - φ y| ≤ C ∧
      m ≤ H.a ∧ m ≤ determinant H ∧ blockTrace H ≤ C ∧
      Real.log (determinant H) = Real.log (determinant (complexHess φ y)) +
        ρ y - 3*t n*(f n y - φ y) + c n) :
    ∀ x ∈ V, ∃ W ∈ 𝓝 x, ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      (∀ z ∈ W, ContDiffAt ℝ ∞ (f n) z ∧ ‖f n z‖ ≤ B) ∧
      BoundedLip W B (fullTrace (f n)) := by
  intro x hx
  obtain ⟨W,hW,B,hB,hf⟩ := hl hV hm hC hφ ht he x hx
  have hx' : {y | |φ y| < |φ x| + 1} ∈ 𝓝 x :=
    (hφ x hx).1.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one _))
  let M := max B (C + (|φ x| + 1))
  have hBM : B ≤ M := le_max_left _ _
  refine ⟨W ∩ (V ∩ {y | |φ y| < |φ x| + 1}),inter_mem hW (inter_mem (hV.mem_nhds hx) hx'),
    M,hB.trans hBM,fun n => ⟨fun z hz => ⟨(he n z hz.2.1).1,?_⟩,?_,?_⟩⟩
  · rw [Real.norm_eq_abs,← sub_add_cancel (f n z) (φ z)]
    exact (abs_add_le _ _).trans ((add_le_add (he n z hz.2.1).2.1 (le_of_lt hz.2.2)).trans
      (le_max_right _ _))
  · exact fun z hz => ((hf n).1 z hz.1).trans hBM
  · exact fun z hz y hy => ((hf n).2 z hz.1 y hy.1).trans
      (mul_le_mul_of_nonneg_right hBM dist_nonneg)

#print axioms local_bounds_II
end PathCompact
end PolarVolumes.LocalLift
