import Geo.Output
import Geo.SideLink

/-! Global labels on an entire centered local model. Moving from the center
through a chart point and slightly beyond it excludes extra active walls. -/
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

theorem active_subset (p : Stratified m b W) {F : Finset (Z 3)}
    (center : actives W (m y) = F) {v : P6.Dual}
    (hv : v ∈ range m) (near : range m ∈ 𝓝[slice b F] v) :
    actives W v ⊆ F := by
  have hx : m y ∈ slice b W := p.normalized ▸ mem_range_self y
  have hs : v ∈ slice b W := p.normalized ▸ hv
  let f (t : ℝ) := (1+t) • v - t • m y
  have form (t : ℝ) (u : E 3) : f t u = (1+t)*v u - t*m y u := rfl
  obtain ⟨O,hO,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp near
  have hf : Continuous f := by unfold f; fun_prop
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ O :=
    mem_nhdsWithin_of_mem_nhds (hf.continuousAt (by simpa [f] using hO : O ∈ 𝓝 (f 0)))
  obtain ⟨t,ho,hp⟩ := (ht.and self_mem_nhdsWithin).exists
  have tp : 0 < t := hp
  have inside : f t ∈ range m := by
    refine sub ⟨ho,?_,?_⟩
    · rw [form,hx.1,hs.1]; ring
    · intro n hn
      rw [← center] at hn
      obtain ⟨hn,hz⟩ := mem_actives.mp hn
      rw [form,hz,mul_zero,sub_zero]
      exact mul_nonneg (by positivity) (hs.2 n hn)
  intro n hn
  obtain ⟨mem,hz⟩ := mem_actives.mp hn
  have h := ((p.labels n).mp mem).2 _ inside
  rw [form,hz,mul_zero,zero_sub,neg_nonneg] at h
  rw [← center]
  exact mem_actives.mpr ⟨mem,le_antisymm
    (le_of_not_gt (fun h' => (mul_pos tp h').not_ge h)) (hx.2 n mem)⟩

theorem active_in_germ (p : Stratified m b W) (g : Germ m b y)
    {z : Y} (hz : z ∈ g.U) : actives W (m z) ⊆ g.W := by
  have eq : actives W (m y) = g.W := Finset.ext (fun n => mem_actives.trans (p.active y g n).symm)
  apply active_subset p eq (mem_range_self z)
  have hm := mem_image_of_mem m hz
  rw [g.region] at hm
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  exact ⟨g.O,g.opened.mem_nhds hm.1,by rw [← g.region]; exact image_subset_range m g.U⟩

theorem wind_fixed (p : Stratified m b W) (hn : n ∈ W) (x : Y) :
    m x (ivec n) = 0 → ∀ t, wind n t • x = x := by
  intro h
  have ha := mem_actives.mpr ⟨hn,h⟩
  by_cases eq : actives W (m x) = {n}
  · exact fun t => (((p.groups x).one eq).2 _).mpr ⟨t,rfl⟩
  have he : ∃ j ∈ actives W (m x), n ≠ j := by
    by_contra! h'
    exact eq (Finset.ext (fun j => by
      rw [Finset.mem_singleton]
      exact ⟨fun hj => (h' j hj).symm, fun e => e.symm ▸ ha⟩))
  obtain ⟨j,hj,ne⟩ := he
  intro t
  apply (((p.groups x).two ne ha hj).2.2 _).mpr
  exact ⟨t,0,by rw [show wind j 0 = 1 by funext i; simp [P2B.wind],mul_one]⟩

theorem wind_nontrivial (prim : Primitive n) : ∃ t, wind n t ≠ 1 := by
  by_contra! he
  apply primitive_nonzero prim
  funext j
  apply eq_speed
  intro t
  change Circle.exp (t * (n j : ℝ)) = Circle.exp (t * 0)
  rw [mul_zero,Circle.exp_zero]
  exact congrFun (he t) j

theorem axis_iff (p : Stratified m b W) (hn : n ∈ W) {x : Y}
    (sub : actives W (m x) ⊆ {n}) :
    (∀ t, wind n t • x = x) ↔ m x (ivec n) = 0 := by
  refine ⟨?_,wind_fixed p hn x⟩
  intro fixed
  by_contra hz
  have empty : actives W (m x) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    have eq := Finset.mem_singleton.mp (sub hj)
    exact hz (eq ▸ (mem_actives.mp hj).2)
  obtain ⟨t,ht⟩ := wind_nontrivial ((p.labels _).mp hn).1.1
  have mem : wind n t ∈ MulAction.stabilizer T x := fixed t
  rw [(p.groups x).free.mp empty,Subgroup.mem_bot] at mem
  exact ht mem

#print axioms axis_iff
#check active_subset
#print axioms active_subset
#print axioms active_in_germ
#print axioms wind_fixed
end Geo.Singular
