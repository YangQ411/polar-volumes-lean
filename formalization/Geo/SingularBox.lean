import Geo.SingularSide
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

namespace Side
variable (s : Side I m W y n) (p : Stratified m b W)

include s in
theorem label : n ∈ W := by
  have h : n ∈ actives W (m y) := by simp [s.atCenter]
  exact (mem_actives.mp h).1

include p in
theorem overlap {x : Y} (hx : x ∈ s.f.target) :
    (x ∈ fixedAxis n Y ↔ (s.f.symm x).2.2 = 0) ∧
    (x ∈ fixedAxis n Y ↔ actives W (m x) = {n}) ∧
    (x ∈ fixedAxis n Y ↔ m x ∈ openSide (range m) n) ∧
    ((s.f.symm x).2.2 ≠ 0 ↔ actives W (m x) = ∅) ∧
    ((s.f.symm x).2.2 ≠ 0 ↔ MulAction.stabilizer T x = ⊥) := by
  have h : x ∈ fixedAxis n Y ↔ m x (ivec n) = 0 := axis_iff p s.label (s.labels x hx)
  have a : x ∈ fixedAxis n Y ↔ (s.f.symm x).2.2 = 0 := by
    rw [h,s.energy x hx,P6.energy_zero]
  have e : x ∈ fixedAxis n Y ↔ actives W (m x) = {n} := by
    rw [h]
    exact ⟨fun hz => Finset.Subset.antisymm (s.labels x hx)
      (Finset.singleton_subset_iff.mpr (mem_actives.mpr ⟨s.label,hz⟩)),
      fun eq => (mem_actives.mp (show n ∈ actives W (m x) by rw [eq]; simp)).2⟩
  have free : (s.f.symm x).2.2 ≠ 0 ↔ actives W (m x) = ∅ := by
    constructor
    · intro hz
      apply Finset.eq_empty_of_forall_notMem
      intro k hk
      have eq := Finset.mem_singleton.mp (s.labels x hx hk)
      exact hz (a.mp (h.mpr (eq ▸ (mem_actives.mp hk).2)))
    · intro he hz
      have bad := e.mp (a.mpr hz)
      simp [he] at bad
  exact ⟨a,e,e.trans (p.side_iff s.label (mem_range_self x)).symm,free,free.trans (p.groups x).free⟩

include p in
theorem punctured_image :
    s.f.symm '' (s.f.target \ fixedAxis n Y) = univ ×ˢ cut s.U := by
  ext z
  constructor
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    have mem := s.f.map_target hx
    rw [s.source] at mem
    exact ⟨trivial,mem.2,fun h => hn ((s.overlap p hx).1.mpr h)⟩
  · rintro ⟨_,hz,hn⟩
    have hs : z ∈ s.f.source := by rw [s.source]; exact ⟨trivial,hz⟩
    have ht := s.f.map_source hs
    refine ⟨s.f z,⟨ht,?_⟩,s.f.left_inv hs⟩
    intro h
    have h₀ := (s.overlap p ht).1.mp h
    rw [show s.f.symm (s.f z) = z from s.f.left_inv hs] at h₀
    exact hn h₀

include p in
theorem punctured :
    Nonempty (↥(s.f.target \ fixedAxis n Y) ≃ₜ K2 × ↥(cut s.U)) := by
  let e := s.f.symm.toOpenPartialHomeomorph
  exact ⟨(e.homeomorphOfImageSubsetSource Set.sdiff_subset (s.punctured_image p)).trans
    ((Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ K2).prodCongr (Homeomorph.refl _)))⟩

include p in
/-- Inside the full side chart choose a uniform product of a real interval
and a disk. Removing the fixed stratum removes zero in each disk. -/
theorem box :
    ∃ (a δ : ℝ) (N : Set Y), 0 < δ ∧ IsOpen N ∧ y ∈ N ∧ N ⊆ s.f.target ∧
      (∀ g : T, MapsTo (fun x => g • x) N N) ∧
      s.f.symm '' (N \ fixedAxis n Y) =
        univ ×ˢ (Metric.ball a δ ×ˢ (Metric.ball (0:ℂ) δ \ {0})) ∧
      Nonempty (↥(N \ fixedAxis n Y) ≃ₜ K2 × ↥(Metric.ball a δ) ×
        ↥(Metric.ball (0:ℂ) δ \ {0})) := by
  have fixY := (s.overlap p s.center).2.1.mpr s.atCenter
  have zero := (s.overlap p s.center).1.mp fixY
  let a := (s.f.symm y).2.1
  have mem := s.f.map_target s.center
  rw [s.source] at mem
  have hm : (a,(0:ℂ)) ∈ s.U := by
    rw [← zero]
    exact mem.2
  obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp s.opened _ hm
  let B := (univ : Set K2) ×ˢ (Metric.ball a δ ×ˢ Metric.ball (0:ℂ) δ)
  have sub : B ⊆ s.f.source := by
    rw [s.source]
    intro z hz
    exact ⟨trivial,ball (by
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hz.2.1,hz.2.2⟩)⟩
  let N := s.f '' B
  have target : N ⊆ s.f.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact s.f.map_source (sub hz)
  have inv {x : Y} (hx : x ∈ N) : s.f.symm x ∈ B := by
    obtain ⟨z,hz,rfl⟩ := hx
    rwa [show s.f.symm (s.f z) = z from s.f.left_inv (sub hz)]
  have bmem {x : Y} (hx : x ∈ s.f.target) (hb : s.f.symm x ∈ B) : x ∈ N :=
    ⟨_,hb,s.f.right_inv hx⟩
  have image : s.f.symm '' (N \ fixedAxis n Y) =
      univ ×ˢ (Metric.ball a δ ×ˢ (Metric.ball (0:ℂ) δ \ {0})) := by
    ext z
    constructor
    · rintro ⟨x,⟨hx,hn⟩,rfl⟩
      exact ⟨trivial,(inv hx).2.1,(inv hx).2.2,fun he =>
        hn ((s.overlap p (target hx)).1.mpr he)⟩
    · rintro ⟨_,h₁,h₂,h₃⟩
      have hz : z ∈ B := ⟨trivial,h₁,h₂⟩
      refine ⟨s.f z,⟨⟨z,hz,rfl⟩,?_⟩,s.f.left_inv (sub hz)⟩
      intro h
      have h₀ := (s.overlap p (s.f.map_source (sub hz))).1.mp h
      rw [show s.f.symm (s.f z) = z from s.f.left_inv (sub hz)] at h₀
      exact h₃ h₀
  refine ⟨a,δ,N,hδ,s.f.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_univ.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)) sub,
    bmem s.center ⟨trivial,Metric.mem_ball_self hδ,by rw [zero]; exact Metric.mem_ball_self hδ⟩,
    target,?_,image,?_⟩
  · intro g x hx
    apply bmem (s.stable g (target hx))
    rw [s.inverse _ _ (target hx)]
    refine ⟨trivial,(inv hx).2.1,?_⟩
    simpa [Metric.mem_ball] using (inv hx).2.2
  · let e := s.f.symm.toOpenPartialHomeomorph
    exact ⟨(e.homeomorphOfImageSubsetSource (Set.sdiff_subset.trans target) image).trans
      ((Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ K2).prodCongr
        (Homeomorph.Set.prod _ _)))⟩

#check overlap
#print axioms overlap
#check punctured
#print axioms punctured
#check box
#print axioms box
end Side
end Geo.Singular
