import Geo.GlobalEndpoints

/-! Face classification using the ordinary definition of a convex face
(IsExtreme plus convexity). No exposedness assumption is needed. -/
open Set P2B P3A Filter Topology Module
noncomputable section
namespace Geo

variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {M : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}
  {F : Set P6.Dual} {n : Z 3} {v y : P6.Dual}

/-- A face containing v contains every feasible point on which the
inequalities active at v vanish. -/
theorem active_extension (e : IsExtreme ℝ {w | positive W w} F)
    (hv : v ∈ F) (hy : positive W y)
    (inc : actives W v ⊆ actives W y) : y ∈ F := by
  let f (t : ℝ) := (1+t) • v - t • y
  have form (t : ℝ) (u : E 3) : f t u = (1+t)*v u - t*y u := rfl
  have hv' : positive W v := e.subset hv
  have hstrict : v ∈ strict (W \ actives W v) := by
    intro m hm
    obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hm
    exact lt_of_le_of_ne (hv' m mem) (fun he => out (mem_actives.mpr ⟨mem,he.symm⟩))
  have hf : Continuous f := by unfold f; fun_prop
  have hnear : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ strict (W \ actives W v) :=
    mem_nhdsWithin_of_mem_nhds (hf.continuousAt ((open_strict _).mem_nhds
      (by simpa [f] using hstrict : f 0 ∈ strict (W \ actives W v))))
  obtain ⟨t,ht,ht'⟩ := (hnear.and self_mem_nhdsWithin).exists
  have tp : 0 < t := ht'
  have pos : positive W (f t) := by
    intro m hm
    by_cases ha : m ∈ actives W v
    · rw [form,(mem_actives.mp ha).2,(mem_actives.mp (inc ha)).2]
      simp
    · exact (ht m (Finset.mem_sdiff.mpr ⟨hm,ha⟩)).le
  apply e.left_mem_of_mem_openSegment hy pos hv
  have d : 0 < 1 + t := by positivity
  refine ⟨t/(1+t),1/(1+t),div_pos tp d,div_pos one_pos d,?_,?_⟩
  · rw [← add_div,add_comm t 1,div_self d.ne']
  · ext u
    change t / (1+t) * y u + 1 / (1+t) * f t u = v u
    rw [form]
    field_simp
    ring

/-- Choose the smallest active set on the face. A midpoint with any
other point has no more active labels, so this minimum is included in
every active set on the face. -/
theorem cone_face_active (e : IsExtreme ℝ {w | positive W w} F) (c : Convex ℝ F)
    (ne : ∃ v ∈ F, v ≠ 0) :
    ∃ v ∈ F, v ≠ 0 ∧ ∀ y, y ∈ F ↔ positive W y ∧ actives W v ⊆ actives W y := by
  classical
  let P (k : ℕ) := ∃ v ∈ F, (actives W v).card = k
  obtain ⟨x,hx,nz⟩ := ne
  have hp : ∃ k, P k := ⟨_,x,hx,rfl⟩
  obtain ⟨v,hv,eq⟩ := Nat.find_spec hp
  have least (y : P6.Dual) (hy : y ∈ F) : actives W v ⊆ actives W y := by
    let z := (1/2 : ℝ) • v + (1/2 : ℝ) • y
    have hz : z ∈ F := c hv hy (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
    have p : positive W v := e.subset hv
    have q : positive W y := e.subset hy
    have common : actives W z ⊆ actives W v ∩ actives W y := by
      intro n hn
      obtain ⟨mem,h⟩ := mem_actives.mp hn
      change 1/2 * v (ivec n) + 1/2 * y (ivec n) = 0 at h
      exact Finset.mem_inter.mpr
        ⟨mem_actives.mpr ⟨mem,by linarith only [h,p n mem,q n mem]⟩,
         mem_actives.mpr ⟨mem,by linarith only [h,p n mem,q n mem]⟩⟩
    have he : actives W z = actives W v := by
      apply Finset.eq_of_subset_of_card_le (fun _ h => (Finset.mem_inter.mp (common h)).1)
      rw [eq]
      exact Nat.find_min' hp ⟨z,hz,rfl⟩
    rw [← he]
    exact fun _ h => (Finset.mem_inter.mp (common h)).2
  by_cases h : v = 0
  · have all : actives W x ⊆ actives W v := by
      intro n hn
      exact mem_actives.mpr ⟨(mem_actives.mp hn).1,by rw [h]; rfl⟩
    exact ⟨x,hx,nz,fun y => ⟨fun hy => ⟨e.subset hy,all.trans (least y hy)⟩,
      fun a => active_extension e hx a.1 a.2⟩⟩
  · exact ⟨v,hv,h,fun y => ⟨fun hy => ⟨e.subset hy,least y hy⟩,
      fun a => active_extension e hv a.1 a.2⟩⟩

theorem Stratified.faces (p : Stratified M b W)
    (e : IsExtreme ℝ (hull (range M)) F) (c : Convex ℝ F) (ne : ∃ v ∈ F, v ≠ 0) :
    F = hull (range M) ∨
    (∃ n ∈ W, F = face (hull (range M)) n) ∨
    (∃ x ∈ (range M).extremePoints ℝ, F = hull {x}) := by
  rw [p.cone] at e
  obtain ⟨v,hv,nv,h⟩ := cone_face_active e c ne
  have hv' : v ∈ hull (range M) := by rw [p.cone]; exact e.subset hv
  obtain ⟨s,hs,x,hx,rfl⟩ := hv'
  have sp : 0 < s := lt_of_le_of_ne hs (fun he => nv (by rw [← he,zero_smul]))
  simp only [active_scale sp] at h
  have card := p.card hx
  rcases Nat.eq_zero_or_pos (actives W x).card with zero | pos
  · left
    ext y
    rw [h,p.cone,Finset.card_eq_zero.mp zero]
    simp
  by_cases one : (actives W x).card = 1
  · obtain ⟨n,hn⟩ := Finset.card_eq_one.mp one
    have hn' : n ∈ W := (mem_actives.mp (show n ∈ actives W x by simp [hn])).1
    right; left
    refine ⟨n,hn',?_⟩
    ext y
    rw [h,p.cone,hn]
    simp [face,hn']
  right; right
  have two : (actives W x).card = 2 := by omega
  refine ⟨x,(p.vertices hx).mpr two,?_⟩
  obtain ⟨n,m,diff,eq⟩ := Finset.card_eq_two.mp two
  have hn : n ∈ actives W x := by simp [eq]
  have hm : m ∈ actives W x := by simp [eq]
  ext y
  rw [h]
  constructor
  · rintro ⟨hy,sub⟩
    have hy' : y ∈ hull (range M) := by rw [p.cone]; exact hy
    obtain ⟨t,ht,z,hz,rfl⟩ := hy'
    refine ⟨t,ht,x,rfl,?_⟩
    obtain rfl | tp := ht.eq_or_lt
    · simp
    rw [active_scale tp] at sub
    have he := p.corner_unique (mem_actives.mp hn).1 (mem_actives.mp hm).1 diff hx hz
      (mem_actives.mp hn).2 (mem_actives.mp (sub hn)).2
      (mem_actives.mp hm).2 (mem_actives.mp (sub hm)).2
    rw [he]
  · rintro ⟨t,ht,u,hu,rfl⟩
    have e' : u = x := hu
    subst u
    have hx' : x ∈ slice b W := p.normalized ▸ hx
    refine ⟨hx'.2.smul ht,?_⟩
    intro k hk
    obtain ⟨mem,hz⟩ := mem_actives.mp hk
    exact mem_actives.mpr ⟨mem,by rw [smul_apply,hz,smul_zero]⟩

#check Stratified.faces
#print axioms Stratified.faces
end Geo
