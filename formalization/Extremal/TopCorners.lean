import Extremal.TopStrips
import Extremal.TopRank
noncomputable section
namespace Extremal
open Set Topology Filter Geo P3A P2B
open scoped Manifold ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 2600
variable {Y : Type} [TopologicalSpace Y] [MulAction T Y]
  {m : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}
variable {E' A : Type} [TopologicalSpace A] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {y : Y} {n k : Z 3}


open Geo.Singular P2T
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

theorem vertex_finite (p : Stratified m b W) : ((range m).extremePoints ℝ).Finite := by
  have fin : (actives W '' (range m).extremePoints ℝ).Finite := by
    refine W.powerset.finite_toSet.subset ?_
    rintro _ ⟨v,_,rfl⟩
    exact Finset.mem_powerset.mpr (fun _ hj => (mem_actives.mp hj).1)
  apply fin.of_finite_image
  intro x hx y hy e
  obtain ⟨i,j,ne,eq⟩ := Finset.card_eq_two.mp ((p.vertices hx.1).mp hx)
  obtain ⟨hi,xi⟩ := mem_actives.mp (show i ∈ actives W x by simp [eq])
  obtain ⟨hj,xj⟩ := mem_actives.mp (show j ∈ actives W x by simp [eq])
  exact p.corner_unique hi hj ne hx.1 hy.1 xi
    (mem_actives.mp (show i ∈ actives W y by simp [← e,eq])).2 xj
    (mem_actives.mp (show j ∈ actives W y by simp [← e,eq])).2

theorem corner_del (p : Stratified m b W) (c : Corner I m W y n k)
    {U : Set P6.Dual} (hu : U ⊆ (range m).extremePoints ℝ) (hy : m y ∉ U) :
    {x | m x ∉ insert (m y) U} ∪ c.f.target = {x | m x ∉ U} ∧
    {x | m x ∉ insert (m y) U} ∩ c.f.target =
      c.f.target \ range (fun g : T => g • y) := by
  have all {x} (hx : x ∈ c.f.target) : m x ∉ U := by
    intro e
    have hc := (p.vertices (mem_range_self x)).mp (hu e)
    have eq := Finset.eq_of_subset_of_card_le (c.labels _ hx)
      (by simp [c.distinct,hc])
    have orb := (c.overlap p hx).2.2.2.mp eq
    exact hy ((p.link.orbit_iff.mpr orb) ▸ e)
  have whole {x} (e : m x = m y) : x ∈ c.f.target := by
    obtain ⟨g,rfl⟩ := p.link.orbit_iff.mp e
    rw [← c.domain]
    exact c.j.inv g _ (c.domain.symm ▸ c.center)
  constructor
  · ext x
    change (m x ∉ insert (m y) U ∨ x ∈ c.f.target) ↔ m x ∉ U
    rw [mem_insert_iff]
    exact ⟨fun h => h.elim (fun he he' => he (Or.inr he')) all,
      fun h => (em (m x = m y)).elim (fun e => Or.inr (whole e))
        (fun ne => Or.inl (not_or.mpr ⟨ne,h⟩))⟩
  · ext x
    change (m x ∉ insert (m y) U ∧ x ∈ c.f.target) ↔
      x ∈ c.f.target ∧ x ∉ range (fun g : T => g • y)
    rw [mem_insert_iff,show x ∈ range (fun g : T => g • y) ↔ m x = m y from p.link.orbit_iff.symm]
    exact ⟨fun h => ⟨h.2,fun e => h.1 (Or.inl e)⟩,
      fun h => ⟨not_or.mpr ⟨h.2,all h.1⟩,h.1⟩⟩

theorem deleted_bound (p : Stratified m b W) {d : ℕ} (hb : P2Link.betti Y d)
    (corner : ∀ y, m y ∈ (range m).extremePoints ℝ →
      ∃ n k, Nonempty (Corner I m W y n k)) :
    bBound ↥(freeLink m W ∪ strips m W) d := by
  rw [strip_cover p]
  have fin := vertex_finite p
  apply Set.Finite.induction_on_subset
    (motive := fun U _ => bBound ↥({x | m x ∉ U}) d) _ fin
  · change bBound ↥({x | m x ∉ (∅ : Set P6.Dual)}) d
    rw [show {x | m x ∉ (∅ : Set P6.Dual)} = univ by ext; simp]
    exact bBound_univ hb
  intro a U ha hu hnu old
  obtain ⟨x,e⟩ := ha.1
  subst a
  obtain ⟨n,k,⟨c⟩⟩ := corner x ha
  obtain ⟨eu,ei⟩ := corner_del p c hu hnu
  apply bBound_open _ c.f.target
  · exact ((fin.subset hu).insert (m x)).isClosed.isOpen_compl.preimage p.link.continuous
  · exact c.f.open_target
  · rw [ei]
    obtain ⟨e⟩ := c.punctured
    exact ⟨fun _ _ => (Fwd.Close.homeo 2 e).injective ((hPunctured c.pos).elim _ _)⟩
  · rwa [eu]

end Extremal
#print axioms Extremal.deleted_bound
