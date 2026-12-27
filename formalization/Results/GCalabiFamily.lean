import Results.GCalabiMoving
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}

open scoped ComplexOrder
open OpenPath Expo

theorem family_bound_II {V : Patch} {x : Z4} (hx : x ∈ V.dom) (u ρ : Z4 → ℝ)
    (hu : ∀ y ∈ V.dom, ContDiffAt ℝ ∞ u y)
    (hr : ∀ y ∈ V.dom, ContDiffAt ℝ ∞ ρ y) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∃ (U : Patch) (K : ℝ), x ∈ U.dom ∧ U.dom ⊆ V.dom ∧ 0 < K ∧
      ∀ t c : ℝ, t ∈ Icc (0:ℝ) 1 →
      ∀ f : Z4 → ℝ, (∀ y ∈ V.dom, let A := complexHess f y
        ContDiffAt ℝ ∞ f y ∧ δ ≤ A.a ∧ δ ≤ determinant A ∧ blockTrace A ≤ C ∧
        Real.log (determinant A) = presc u ρ t c y - (3*t)*f y) →
      ∃ m : Metric U, m.BoundsII K (3*t) ∧
        ∀ (y : U.dom) i j, ev y (m.G i j) = OpenPath.matrix (complexHess f y) j i := by
  obtain ⟨U,M,hxU,h,hM,H⟩ := presc_control (V:=V) hx u ρ hu hr
  let K := max (max C (C/δ)) M
  have hm : M ≤ K := le_max_right _ _
  have hk := hM.trans_le hm
  have hk' : K ≤ 4*K := by linarith
  refine ⟨U,4*K,hxU,h,by positivity,?_⟩
  intro t c ht f hf
  have hL : ∀ y ∈ U.dom, ContDiffAt ℝ ∞ (presc u ρ t c) y :=
    fun y hy => presc_smooth t c (hu _ (h hy)) (hr _ (h hy))
  obtain ⟨m,hg,hp⟩ := metric_moving (U:=U) f _ (3*t) (fun y hy => (hf _ (h hy)).1) hL
    (fun y hy => hδ.trans_le (hf _ (h hy)).2.2.1) (fun y hy => (hf _ (h hy)).2.2.2.2)
  have ht' : |3*t| ≤ 3 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
  refine ⟨m,⟨ht',?_⟩,hg⟩
  intro y
  obtain ⟨_,ha,hd,htr,_⟩ := hf y (h y.property)
  obtain ⟨hG,hH,bG,bH⟩ := paired_bounds hδ m y _ ha hd htr (hg y)
  have h1 (i j : Ix) : ‖ev y (m.G i j)‖ ≤ K :=
    (bG i j).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h2 (i j : Ix) : ‖ev y (m.P i j + cn ((3*t:ℝ):ℂ) * m.G i j)‖ ≤ K := by
    rw [hp]
    exact (H t c ht hL y i j 0).1.trans hm
  refine ⟨hG,hH,fun i j => (h1 i j).trans hk',
    fun i j => (bH i j).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hk')),
    ?_,fun i j => (h2 i j).trans hk',?_⟩
  · intro i j
    have h3 := h2 i j
    rw [map_add,map_mul,ev_cn] at h3
    exact moving_entry_bound _ _ _ _ ht' (h1 i j) h3
  · intro i j k
    rw [hp]
    exact ((H t c ht hL y j k i).2.trans hm).trans hk'

#print axioms family_bound_II
end PolarVolumes.LocalLift.Calabi
