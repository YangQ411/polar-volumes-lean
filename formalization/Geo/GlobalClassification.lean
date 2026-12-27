import Geo.GlobalFaces
import Geo.GlobalQuotient

/-! Maximal proper faces are precisely the closed cone facets. Vertex
rays are exactly the intersections of adjacent facets. -/
open Set P2B P3A Filter Topology Module
noncomputable section
namespace Geo

def coneFacets (K : Set P6.Dual) : Set (Set P6.Dual) :=
  {F | IsExtreme ℝ K F ∧ Convex ℝ F ∧ F ≠ K ∧ (∃ v ∈ F, v ≠ 0) ∧
    ∀ G, IsExtreme ℝ K G → Convex ℝ G → F ⊆ G → G ≠ K → G = F}

variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {M : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}
  {F : Set P6.Dual} {n m : Z 3} {v : P6.Dual}

namespace Stratified

theorem coneFace (p : Stratified M b W) (hn : n ∈ W) :
    IsExtreme ℝ (hull (range M)) (face (hull (range M)) n) ∧
    Convex ℝ (face (hull (range M)) n) := by
  constructor
  · refine ⟨fun _ hv => hv.1,?_⟩
    rintro x hx y hy _ hz ⟨a,c,ha,hc,_,rfl⟩
    refine ⟨hx,?_⟩
    rw [p.cone] at hx hy
    have h : a*x (ivec n) + c*y (ivec n) = 0 := hz.2
    exact le_antisymm (le_of_not_gt fun hp =>
      (add_pos_of_pos_of_nonneg (mul_pos ha hp) (mul_nonneg hc.le (hy _ hn))).ne' h) (hx _ hn)
  · rintro x ⟨hx,xn⟩ y ⟨hy,yn⟩ a c ha hc he
    refine ⟨p.convex hx hy ha hc he,?_⟩
    change a * x (ivec n) + c * y (ivec n) = 0
    rw [xn,yn,mul_zero,mul_zero,add_zero]

theorem ray_inter (p : Stratified M b W) (hv : v ∈ range M)
    (hn : n ∈ actives W v) (hm : m ∈ actives W v) (diff : n ≠ m) :
    hull {v} = face (hull (range M)) n ∩ face (hull (range M)) m := by
  obtain ⟨nn,vn⟩ := mem_actives.mp hn
  obtain ⟨mm,vm⟩ := mem_actives.mp hm
  ext u
  constructor
  · rintro ⟨t,ht,y,hy,rfl⟩
    have he : y = v := hy
    subst y
    have h : t • v ∈ hull (range M) := ⟨t,ht,v,hv,rfl⟩
    exact ⟨⟨h,by rw [smul_apply,vn,smul_zero]⟩,h,by rw [smul_apply,vm,smul_zero]⟩
  · rintro ⟨⟨⟨t,ht,y,hy,rfl⟩,yn⟩,_,ym⟩
    refine ⟨t,ht,v,rfl,?_⟩
    obtain rfl | tp := ht.eq_or_lt
    · simp
    have he := p.corner_unique nn mm diff hv hy vn
      ((mul_eq_zero.mp (show t * y (ivec n) = 0 from yn)).resolve_left tp.ne') vm
      ((mul_eq_zero.mp (show t * y (ivec m) = 0 from ym)).resolve_left tp.ne')
    rw [he]

theorem ray_face (p : Stratified M b W) (hv : v ∈ (range M).extremePoints ℝ) :
    IsExtreme ℝ (hull (range M)) (hull {v}) ∧ Convex ℝ (hull {v}) := by
  obtain ⟨n,m,diff,eq⟩ := Finset.card_eq_two.mp ((p.vertices hv.1).mp hv)
  have hn : n ∈ actives W v := by simp [eq]
  have hm : m ∈ actives W v := by simp [eq]
  rw [p.ray_inter hv.1 hn hm diff]
  obtain ⟨en,cn⟩ := p.coneFace (mem_actives.mp hn).1
  obtain ⟨em,cm⟩ := p.coneFace (mem_actives.mp hm).1
  exact ⟨en.inter em,cn.inter cm⟩

theorem cone_proper (p : Stratified M b W) (hn : n ∈ W) :
    face (hull (range M)) n ≠ hull (range M) := by
  obtain ⟨z,hz,_,hi⟩ := p.full
  rw [p.interiorCone] at hi
  intro eq
  have hh : z ∈ face (hull (range M)) n := by
    rw [eq]
    exact ⟨1,zero_le_one,z,hz,one_smul _ _⟩
  exact (hi _ hn).ne' hh.2

theorem cone_witness (p : Stratified M b W) (hn : n ∈ W) :
    ∃ v ∈ face (hull (range M)) n, v ≠ 0 ∧ actives W v = {n} := by
  obtain ⟨v,hv,hz,hs,_⟩ := p.irredundant _ hn
  have nv : v ≠ 0 := by
    rw [p.normalized] at hv
    intro h
    have eq := hv.1
    rw [h] at eq
    norm_num at eq
  refine ⟨v,⟨⟨1,zero_le_one,v,hv,one_smul _ _⟩,hz⟩,nv,?_⟩
  ext m
  rw [mem_actives,Finset.mem_singleton]
  constructor
  · rintro ⟨hm,he⟩
    by_contra diff
    exact (hs m (Finset.mem_erase.mpr ⟨diff,hm⟩)).ne' he
  · rintro rfl
    exact ⟨hn,hz⟩

theorem cone_facet (p : Stratified M b W) (hn : n ∈ W) :
    face (hull (range M)) n ∈ coneFacets (hull (range M)) := by
  obtain ⟨v,hv,nz,eq⟩ := p.cone_witness hn
  obtain ⟨e,c⟩ := p.coneFace hn
  refine ⟨e,c,p.cone_proper hn,⟨v,hv,nz⟩,?_⟩
  intro G hG cg sub proper
  obtain h | ⟨m,hm,he⟩ | ⟨x,hx,he⟩ := p.faces hG cg ⟨v,sub hv,nz⟩
  · exact (proper h).elim
  · have mem : v ∈ face (hull (range M)) m := he ▸ sub hv
    have mn : m ∈ actives W v := mem_actives.mpr ⟨hm,mem.2⟩
    rw [eq,Finset.mem_singleton] at mn
    rwa [mn] at he
  · have mem : v ∈ hull {x} := he ▸ sub hv
    obtain ⟨s,hs,y,hy,rfl⟩ := mem
    have hxy : y = x := hy
    subst y
    have sp : 0 < s := lt_of_le_of_ne hs (fun h => nz (by rw [← h,zero_smul]))
    rw [active_scale sp] at eq
    have ht := (p.vertices hx.1).mp hx
    simp [eq] at ht

theorem cone_bijection (p : Stratified M b W) :
    BijOn (face (hull (range M))) (↑W) (coneFacets (hull (range M))) := by
  refine ⟨fun _ hn => p.cone_facet hn,?_,?_⟩
  · intro n hn m hm eq
    obtain ⟨v,hv,_,he⟩ := p.cone_witness hn
    rw [eq] at hv
    have mn : m ∈ actives W v := mem_actives.mpr ⟨hm,hv.2⟩
    rw [he,Finset.mem_singleton] at mn
    exact mn.symm
  · rintro F ⟨e,c,proper,ne,maximal⟩
    obtain h | ⟨n,hn,he⟩ | ⟨x,hx,he⟩ := p.faces e c ne
    · exact (proper h).elim
    · exact ⟨n,hn,he.symm⟩
    · obtain ⟨n,m,diff,eq⟩ := Finset.card_eq_two.mp ((p.vertices hx.1).mp hx)
      have hn : n ∈ actives W x := by simp [eq]
      have hm : m ∈ actives W x := by simp [eq]
      have mem := (mem_actives.mp hn).1
      obtain ⟨hf,hc⟩ := p.coneFace mem
      refine ⟨n,mem,maximal _ hf hc ?_ (p.cone_proper mem)⟩
      rw [he,p.ray_inter hx.1 hn hm diff]
      exact inter_subset_left

#check cone_bijection
#print axioms cone_bijection
#check ray_face
#print axioms ray_face
end Stratified
end Geo
