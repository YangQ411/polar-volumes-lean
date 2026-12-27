import Geo.GlobalVertices

/-! Actual sides are cut out by arbitrary supporting real linear forms.
Adjacency is intersection of distinct closed sides in the normalized link,
equivalently intersection of the corresponding cone faces away from zero. -/
open Set P2B P3A Filter Topology Module
noncomputable section
namespace Geo

def facetSets (K : Set P6.Dual) : Set (Set P6.Dual) :=
  {F | (∃ u : E 3, u ≠ 0 ∧ (∀ v ∈ K, 0 ≤ v u) ∧ F = {v ∈ K | v u = 0}) ∧
    ∃ x ∈ F, ∃ y ∈ F, x ≠ y}

def Adjacent (K : Set P6.Dual) (n m : Z 3) : Prop :=
  n ≠ m ∧ (face K n ∩ face K m).Nonempty

variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {M : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}
  {n m : Z 3} {v : P6.Dual} {x : Y}

theorem Polyhedral.facet_bijection (p : Polyhedral M b W) :
    BijOn (face (range M)) (↑W) (facetSets (range M)) := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨⟨pn,u,hu,w,hw,diff,hu',hw'⟩,side⟩ := (p.labels n).mp hn
    exact ⟨⟨ivec n,primitive_nonzero pn,side,rfl⟩,u,⟨hu,hu'⟩,w,⟨hw,hw'⟩,diff.symm⟩
  · intro n hn m hm he
    obtain ⟨z,hz,_,hi⟩ := p.full
    rw [p.interiorCone] at hi
    obtain ⟨⟨pn,u,hu,w,hw,diff,hu',hw'⟩,_⟩ := (p.labels n).mp hn
    have hu'' : u ∈ face (range M) m := he ▸ (show u ∈ face (range M) n from ⟨hu,hu'⟩)
    have hw'' : w ∈ face (range M) m := he ▸ (show w ∈ face (range M) n from ⟨hw,hw'⟩)
    rw [p.normalized] at hu hw
    exact label_unique hu.1 hw.1 diff.symm pn ((p.labels m).mp hm).1.1 hu' hw'
      hu''.2 hw''.2 (hi _ hn) (hi _ hm).le
  · rintro _ ⟨⟨u,hu,side,rfl⟩,v,⟨hv,hv'⟩,w,⟨hw,hw'⟩,diff⟩
    obtain ⟨n,hn,_,_,a,ha,rfl⟩ := p.supports u hu side v hv w hw diff hv' hw'
    refine ⟨n,hn,?_⟩
    ext z
    simp [face,map_smul,smul_eq_mul,ha.ne']

theorem active_scale {t : ℝ} (ht : 0 < t) :
    actives W (t • v) = actives W v := by
  ext n
  simp only [mem_actives,smul_apply,smul_eq_mul,mul_eq_zero,ht.ne',false_or]

theorem adjacent_cone {K : Set P6.Dual} (lev : ∀ v ∈ K, v b = 1/2) :
    Adjacent K n m ↔ n ≠ m ∧
      ∃ w ∈ face (hull K) n ∩ face (hull K) m, w ≠ 0 := by
  constructor
  · rintro ⟨ne,v,⟨hv,hvn⟩,_,hvm⟩
    have mem : v ∈ hull K := ⟨1,zero_le_one,v,hv,one_smul _ _⟩
    refine ⟨ne,v,⟨⟨mem,hvn⟩,mem,hvm⟩,?_⟩
    intro h
    have e := lev v hv
    rw [h] at e
    norm_num at e
  · rintro ⟨ne,w,⟨⟨⟨t,ht,v,hv,rfl⟩,hn⟩,_,hm⟩,nz⟩
    have nt : t ≠ 0 := fun e => nz (e.symm ▸ zero_smul ℝ v)
    exact ⟨ne,v,⟨hv,(mul_eq_zero.mp (show t * v (ivec n) = 0 from hn)).resolve_left nt⟩,
      hv,(mul_eq_zero.mp (show t * v (ivec m) = 0 from hm)).resolve_left nt⟩

structure Stratified (M : Y → P6.Dual) (b : E 3) (W : Finset (Z 3)) : Prop extends
    Polyhedral M b W where
  groups : ∀ x, OrbitLabels (MulAction.stabilizer T x) (actives W (M x))

namespace Stratified

theorem card (p : Stratified M b W) (hv : v ∈ range M) : (actives W v).card ≤ 2 := by
  obtain ⟨y,rfl⟩ := hv
  exact (p.groups y).card_le

theorem interior (p : Stratified M b W) (x : Y) :
    range M ∈ 𝓝[{w : P6.Dual | w b = 1/2}] (M x) ↔ MulAction.stabilizer T x = ⊥ :=
  (p.free_iff (mem_range_self x)).trans (p.groups x).free

theorem vertices (p : Stratified M b W) (hv : v ∈ range M) :
    v ∈ (range M).extremePoints ℝ ↔ (actives W v).card = 2 :=
  p.vertex_iff hv (p.card hv)

theorem open_side (p : Stratified M b W) (hn : n ∈ W)
    (hx : M x ∈ openSide (range M) n) :
    Primitive n ∧ ∀ g : T, g • x = x ↔ ∃ t, wind n t = g :=
  (p.groups x).one ((p.side_iff hn (mem_range_self x)).mp hx)

theorem adjacent (p : Stratified M b W) (hn : n ∈ W) (hm : m ∈ W)
    (adj : Adjacent (range M) n m) :
    BasisPair n m ∧ ∃ v ∈ (range M).extremePoints ℝ,
      face (range M) n ∩ face (range M) m = {v} ∧ actives W v = {n,m} ∧
      ∀ x, M x = v → WindPair (MulAction.stabilizer T x) n m := by
  obtain ⟨ne,v,⟨hv,hvn⟩,_,hvm⟩ := adj
  have an := mem_actives.mpr ⟨hn,hvn⟩
  have am := mem_actives.mpr ⟨hm,hvm⟩
  obtain ⟨x,rfl⟩ := hv
  obtain ⟨eq,basis,_⟩ := (p.groups x).two ne an am
  refine ⟨basis,M x,p.vertex (mem_range_self x) an am ne,?_,eq,?_⟩
  · ext q
    exact ⟨fun h => p.corner_unique hn hm ne h.1.1 (mem_range_self x)
        h.1.2 hvn h.2.2 hvm, by
      rintro rfl
      exact ⟨⟨mem_range_self x,hvn⟩,mem_range_self x,hvm⟩⟩
  · intro y hy
    exact ((p.groups y).two ne (by rw [hy]; exact an) (by rw [hy]; exact am)).2.2

theorem corner (p : Stratified M b W) (hx : M x ∈ (range M).extremePoints ℝ) :
    ∃ n ∈ W, ∃ m ∈ W, Adjacent (range M) n m ∧ actives W (M x) = {n,m} ∧
      BasisPair n m ∧ WindPair (MulAction.stabilizer T x) n m := by
  obtain ⟨n,m,ne,eq⟩ := Finset.card_eq_two.mp ((p.vertices (mem_range_self x)).mp hx)
  have an : n ∈ actives W (M x) := by simp [eq]
  have am : m ∈ actives W (M x) := by simp [eq]
  obtain ⟨hn,hvn⟩ := mem_actives.mp an
  obtain ⟨hm,hvm⟩ := mem_actives.mp am
  exact ⟨n,hn,m,hm,⟨ne,_,⟨mem_range_self x,hvn⟩,mem_range_self x,hvm⟩,
    (p.groups x).two ne an am⟩

end Stratified

theorem labeledModel [T2Space Y] [ContinuousSMul T Y] [CompactSpace Y] [ConnectedSpace Y]
    (hc : Continuous M) (level : ∀ y, M y b = 1/2) (chart : LabeledGerms M b) :
    ∃ W, Stratified M b W := by
  obtain ⟨W,p,groups⟩ := labeledGlobal hc level chart
  exact ⟨W,p,groups⟩

#check labeledModel
#print axioms labeledModel
#print axioms Polyhedral.facet_bijection
#print axioms Stratified.interior
#print axioms Stratified.vertices
#print axioms Stratified.open_side
#print axioms Stratified.adjacent
#print axioms Stratified.corner
#print axioms adjacent_cone
#print axioms active_scale
end Geo
