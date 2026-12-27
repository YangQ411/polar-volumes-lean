import Results.FMetricControl
import Results.FMetricConstruct
import Results.FMetricMatrix
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000
variable {U : Patch}

open scoped ComplexOrder
open OpenPath Expo

theorem family_bound {V : Patch} {x : Z4} (hx : x ∈ V.dom) (u ρ : Z4 → ℝ)
    (hu : ∀ y ∈ V.dom, ContDiffAt ℝ ∞ u y)
    (hr : ∀ y ∈ V.dom, ContDiffAt ℝ ∞ ρ y) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∃ (U : Patch) (K : ℝ), x ∈ U.dom ∧ U.dom ⊆ V.dom ∧ 0 < K ∧
      ∀ t c : ℝ, t ∈ Icc (0:ℝ) 1 →
      ∀ f : Z4 → ℝ, (∀ y ∈ V.dom, let A := complexHess f y
        ContDiffAt ℝ ∞ f y ∧ δ ≤ A.a ∧ δ ≤ determinant A ∧ blockTrace A ≤ C ∧
        Real.log (determinant A) = presc u ρ t c y) →
      ∃ m : Metric U, m.Bounds K ∧
        ∀ (y : U.dom) i j, ev y (m.G i j) = OpenPath.matrix (complexHess f y) j i := by
  obtain ⟨U,M,hxU,h,hM,H⟩ := presc_control (V:=V) hx u ρ hu hr
  let K := max (max C (C/δ)) M
  refine ⟨U,K,hxU,h,hM.trans_le (le_max_right _ _),?_⟩
  intro t c ht f hf
  have hL : ∀ y ∈ U.dom, ContDiffAt ℝ ∞ (presc u ρ t c) y :=
    fun y hy => presc_smooth t c (hu _ (h hy)) (hr _ (h hy))
  obtain ⟨m,_,hg,hp⟩ := metric_of_potential (U:=U) f _ (fun y hy => (hf _ (h hy)).1) hL
    (fun y hy => hδ.trans_le (hf _ (h hy)).2.2.1) (fun y hy => (hf _ (h hy)).2.2.2.2)
  refine ⟨m,?_,hg⟩
  intro y
  obtain ⟨_,ha,hd,htr,_⟩ := hf y (h y.property)
  obtain ⟨hG,hH,bG,bH⟩ := paired_bounds hδ m y _ ha hd htr (hg y)
  refine ⟨hG,hH,fun i j => (bG i j).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun i j => (bH i j).trans ((le_max_right _ _).trans (le_max_left _ _)),?_,?_⟩
  · intro i j
    rw [hp]
    exact (H t c ht hL y i j 0).1.trans (le_max_right _ _)
  · intro i j k
    rw [hp]
    exact (H t c ht hL y j k i).2.trans (le_max_right _ _)

#print axioms family_bound
end PolarVolumes.LocalLift.Calabi