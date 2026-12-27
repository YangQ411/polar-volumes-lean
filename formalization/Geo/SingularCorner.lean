import Geo.SingularBox
noncomputable section
open P3A P2B P3 Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo.Singular
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
variable {Y E' A : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace A]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {y : Y} {W : Finset (Z 3)}
  {m : Y → P6.Dual} {b : E 3} {n k : Z 3}


def values (m : Y → P6.Dual) (n k : Z 3) (x : Y) :=
  (m x (ivec n),m x (ivec k))

structure Corner (I : ModelWithCorners ℝ E' A) (m : Y → P6.Dual) (W : Finset (Z 3))
    (y : Y) (n k : Z 3) where
  δ : ℝ
  pos : 0 < δ
  f : PartialDiffeomorph P4.linkModel I (Circle × P4.Z) Y ∞
  source : f.source = P4.cyl Circle 0 δ
  j : P6.Chart (fun (g : T) x => g • x) (values m n k) (δ^2/2)
  domain : j.e.source = f.target
  inverse : ⇑j.e = ⇑f.symm
  center : y ∈ f.target
  atCenter : actives W (m y) = {n,k}
  distinct : n ≠ k
  labels : ∀ x ∈ f.target, actives W (m x) ⊆ {n,k}
  punctured : Nonempty (↥(f.target \ range (fun g : T => g • y)) ≃ₜ
    Circle × ↥(P6.Chart.punctured (δ^2/2)))

variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
  {d : Base X V} {M : X → P6.Dual} {r : X → ℝ} {i : Y → X}
variable [T2Space X] [ConnectedSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [IsManifold 𝓘(ℝ,V) ∞ X] [ContinuousSMul T X] [FaithfulSMul T X]


theorem cornerOverlap (l : Level i M b) (p : Stratified (M ∘ i) b W)
    (c : AtUnit d b M r) (hr : finrank ℝ d.K = 2) (hy : d.p = i y)
    (hi : ContMDiff I 𝓘(ℝ,V) ∞ i) (hp : ContMDiff 𝓘(ℝ,V) I ∞ l.pr)
    (unit : ∀ y, r (i y) = 1) (right : ∀ x, r x = 1 → i (l.pr x) = x) :
    ∃ n k, Nonempty (Corner I (M ∘ i) W y n k) := by
  obtain ⟨B,δ,f,j,q,hδ,hs,ht,_,hf,hq,hw,pun⟩ :=
    cornerModel c hr i l.pr hi hp l.left unit right l.compat
  have he : l.pr d.p = y := by rw [hy,l.left y]
  rw [← he]
  refine ⟨B.U (0,coordZ 0),B.U (0,coordZ 1),
    ⟨⟨δ,hδ,f,hs,j,ht,hf,hq ▸ q.mem,?_,axes_ne B.U,?_,pun⟩⟩⟩
  · rw [← hw]
    exact Finset.ext fun n => mem_actives.trans (p.active _ q n).symm
  · intro x hx
    rw [← hw]
    exact active_in_germ p q (hq.symm ▸ hx)

namespace Corner
variable (c : Corner I m W y n k)

include c in
theorem members : n ∈ W ∧ k ∈ W :=
  ⟨(mem_actives.mp (show n ∈ actives W (m y) by simp [c.atCenter])).1,
    (mem_actives.mp (show k ∈ actives W (m y) by simp [c.atCenter])).1⟩

theorem zero_iff {x : Y} (hx : x ∈ c.f.target) :
    (n ∈ actives W (m x) ↔ (c.f.symm x).2.1 = 0) ∧
    (k ∈ actives W (m x) ↔ (c.f.symm x).2.2 = 0) := by
  have h := c.j.normal x (c.domain.symm ▸ hx)
  rw [c.inverse] at h
  have e₁ : m x (ivec n) = P6.energy (c.f.symm x).2.1 := congrArg Prod.fst h
  have e₂ : m x (ivec k) = P6.energy (c.f.symm x).2.2 := congrArg Prod.snd h
  simp only [mem_actives,c.members.1,c.members.2,true_and,e₁,e₂,P6.energy_zero]

theorem orbit_iff {x : Y} (hx : x ∈ c.f.target) :
    x ∈ range (fun g : T => g • y) ↔ (c.f.symm x).2.1 = 0 ∧ (c.f.symm x).2.2 = 0 := by
  have h : values m n k y = 0 := Prod.ext
    (mem_actives.mp (show n ∈ actives W (m y) by simp [c.atCenter])).2
    (mem_actives.mp (show k ∈ actives W (m y) by simp [c.atCenter])).2
  have hm : x ∈ c.j.e.source := c.domain.symm ▸ hx
  have hy : y ∈ c.j.e.source := c.domain.symm ▸ c.center
  rw [← c.j.fiber hy,mem_inter_iff,and_iff_right hm,mem_preimage,mem_singleton_iff,
    h,c.j.normal x hm,c.inverse]
  simp [P6.moment,Prod.ext_iff]

theorem overlap (p : Stratified m b W) {x : Y} (hx : x ∈ c.f.target) :
    (actives W (m x) = ∅ ↔ (c.f.symm x).2.1 ≠ 0 ∧ (c.f.symm x).2.2 ≠ 0) ∧
    (m x ∈ openSide (range m) n ↔ (c.f.symm x).2.1 = 0 ∧ (c.f.symm x).2.2 ≠ 0) ∧
    (m x ∈ openSide (range m) k ↔ (c.f.symm x).2.1 ≠ 0 ∧ (c.f.symm x).2.2 = 0) ∧
    (actives W (m x) = {n,k} ↔ x ∈ range (fun g : T => g • y)) := by
  have sub := c.labels x hx
  obtain ⟨en,ek⟩ := c.zero_iff hx
  rw [p.side_iff c.members.1 (mem_range_self x),p.side_iff c.members.2 (mem_range_self x),
    c.orbit_iff hx]
  simp only [ne_eq,← en,← ek]
  have ne := c.distinct
  have classify (l) (hl : l ∈ actives W (m x)) : l = n ∨ l = k := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using sub hl
  refine ⟨⟨fun h => by simp [h],fun h => ?_⟩,
    ⟨fun h => by simp [h,ne.symm],fun h => ?_⟩,
    ⟨fun h => by simp [h,ne],fun h => ?_⟩,
    ⟨fun h => by simp [h],fun h => ?_⟩⟩
  · exact Finset.eq_empty_of_forall_notMem fun j hj => by
      rcases classify j hj with rfl | rfl
      · exact h.1 hj
      · exact h.2 hj
  · apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h.1)
    intro j hj
    exact Finset.mem_singleton.mpr ((classify j hj).resolve_right (fun e => h.2 (e ▸ hj)))
  · apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr h.2)
    intro j hj
    exact Finset.mem_singleton.mpr ((classify j hj).resolve_left (fun e => h.1 (e ▸ hj)))
  · exact Finset.Subset.antisymm sub (by
      intro j hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact h.1
      · exact h.2)

theorem punctured_strata (p : Stratified m b W) :
    c.f.target \ range (fun g : T => g • y) =
      {x ∈ c.f.target | MulAction.stabilizer T x = ⊥ ∨
        m x ∈ openSide (range m) n ∨ m x ∈ openSide (range m) k} := by
  ext x
  simp only [Set.mem_sdiff,Set.mem_ofPred_eq]
  by_cases hx : x ∈ c.f.target
  · obtain ⟨a,h,j,_⟩ := c.overlap p hx
    rw [c.orbit_iff hx,← (p.groups x).free,a,h,j]
    tauto
  · simp [hx]

#check cornerOverlap
#print axioms cornerOverlap
#check overlap
#print axioms overlap
#check punctured_strata
#print axioms punctured_strata
end Corner
end Geo.Singular
