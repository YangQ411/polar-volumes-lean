import Geo.Section
import Geo.ExtendNormal

noncomputable section
open P3 P3A P2B Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
variable {S H V X D A E' Y : Type*} [Group S] [Group H]
  [TopologicalSpace S] [TopologicalSpace X] [MulAction T X] [ContinuousSMul T X]
  [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace A] [ChartedSpace A S]
  {I : ModelWithCorners ℝ E' A} {M : X → P6.Dual} {b : E 3} {i : Y → X}
  {w : D} {R : ℝ} {rot : H → D → D} {σ : D → X} {split : T ≃* S × H}
  {Φ : PartialDiffeomorph (I.prod 𝓘(ℝ,D)) 𝓘(ℝ,V) (S × D) X ∞}

theorem tubeGerm (a : Level i M b) {y : Y} (h : P4.IsTube split σ rot w R Φ)
    (center : σ w = i y) (W : Finset (Z 3))
    (active : ∀ n ∈ W, Primitive n ∧ M (i y) (ivec n) = 0 ∧ W = {n})
    (bound : ∀ x ∈ Φ.source, positive W (M (Φ x)))
    (same : ∀ x ∈ Φ.source, ∀ z ∈ Φ.source, M (Φ x) = M (Φ z) → ∃ t, rot t x.2 = z.2)
    (ray : P6.Dual → D) (cont : Continuous ray) (zero : ray (M (i y)) = w)
    (value : ∀ v, positive W v → (1,ray v) ∈ Φ.source → M (Φ (1,ray v)) = v) :
    ∃ q : Germ (M ∘ i) b y, q.W = W ∧ q.U ⊆ i ⁻¹' Φ.target := by
  have mem : i y ∈ Φ.target := h.orbit ⟨1,by simp [center]⟩
  refine neighborhood a Φ.open_target mem h.inv ?_ W ?_ active (fun v => Φ (1,ray v)) ?_
  · intro x hx z hz he
    have lx := Φ.right_inv hx
    have lz := Φ.right_inv hz
    obtain ⟨t,ht⟩ := same _ (Φ.map_target hx) _ (Φ.map_target hz) (by rw [lx,lz,he])
    let g := split.symm ((Φ.symm z).1 * (Φ.symm x).1⁻¹,t)
    have eq : P4.modelAct split rot g (Φ.symm x) = Φ.symm z := by
      unfold g P4.modelAct
      rw [split.apply_symm_apply]
      exact Prod.ext (inv_mul_cancel_right _ _) ht
    exact ⟨g,by rw [← lx,← h.equiv _ _ (Φ.map_target hx)]; exact (congrArg (fun u => Φ u) eq).trans lz⟩
  · intro x hx
    simpa only [Φ.right_inv hx] using bound _ (Φ.map_target hx)
  · have hc : Continuous (fun v => ((1:S),ray v)) := continuous_const.prodMk cont
    have hs : ((1:S),ray (M (i y))) ∈ Φ.source := by
      rw [zero,h.source]
      exact ⟨mem_univ _,Metric.mem_ball_self h.pos⟩
    filter_upwards [hc.continuousAt (Φ.open_source.mem_nhds hs)] with v hv
    exact fun hW => ⟨Φ.map_source hv,value v hW hv,
      (Φ.toOpenPartialHomeomorph.continuousAt hv).comp (f := fun v => ((1:S),ray v)) hc.continuousAt⟩
end Geo
#print axioms Geo.tubeGerm
