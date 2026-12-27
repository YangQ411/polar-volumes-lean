import Geo.GlobalGroups

/-! Geometric, rather than combinatorial, characterization of all three
strata in the normalized section. -/
open Set P2B P3A Filter Topology Module
noncomputable section
namespace Geo

def face (K : Set P6.Dual) (n : Z 3) : Set P6.Dual :=
  {v ∈ K | v (ivec n) = 0}

def openSide (K : Set P6.Dual) (n : Z 3) : Set P6.Dual :=
  {v ∈ face K n | ∃ x ∈ face K n, ∃ y ∈ face K n, x ≠ y ∧ v ∈ openSegment ℝ x y}

variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {M : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)} {v x y : P6.Dual} {n m : Z 3}

namespace Polyhedral

theorem free_iff (p : Polyhedral M b W) (hv : v ∈ range M) :
    range M ∈ 𝓝[{w : P6.Dual | w b = 1/2}] v ↔ actives W v = ∅ := by
  rw [p.interiorLink v hv]
  constructor
  · intro hs
    apply Finset.eq_empty_of_forall_notMem
    intro n hn
    obtain ⟨h,hz⟩ := mem_actives.mp hn
    exact (hs n h).ne hz.symm
  · intro he n hn
    exact lt_of_le_of_ne (((p.labels n).mp hn).2 v hv)
      (fun hz => by
        have hm : n ∈ actives W v := mem_actives.mpr ⟨hn,hz.symm⟩
        simp [he] at hm)

theorem corner_unique (p : Polyhedral M b W) (hn : n ∈ W) (hm : m ∈ W)
    (ne : n ≠ m) (hx : x ∈ range M) (hy : y ∈ range M)
    (xn : x (ivec n) = 0) (yn : y (ivec n) = 0)
    (xm : x (ivec m) = 0) (ym : y (ivec m) = 0) : x = y := by
  by_contra diff
  obtain ⟨z,hz,_,hi⟩ := p.full
  rw [p.interiorCone] at hi
  rw [p.normalized] at hx hy
  exact ne (label_unique hx.1 hy.1 diff ((p.labels _).mp hn).1.1
    ((p.labels _).mp hm).1.1 xn yn xm ym (hi _ hn) (hi _ hm).le)

theorem zero_left (p : Polyhedral M b W) (hn : n ∈ actives W v)
    (hx : x ∈ range M) (hy : y ∈ range M) (hseg : v ∈ openSegment ℝ x y) :
    x (ivec n) = 0 := by
  obtain ⟨hm,hz⟩ := mem_actives.mp hn
  obtain ⟨a,c,ha,hc,_,rfl⟩ := hseg
  have h := ((p.labels _).mp hm).2
  change a * x (ivec n) + c * y (ivec n) = 0 at hz
  exact le_antisymm (le_of_not_gt fun hp =>
    (add_pos_of_pos_of_nonneg (mul_pos ha hp) (mul_nonneg hc.le (h _ hy))).ne' hz) (h _ hx)

theorem vertex (p : Polyhedral M b W) (hv : v ∈ range M)
    (hn : n ∈ actives W v) (hm : m ∈ actives W v) (ne : n ≠ m) :
    v ∈ (range M).extremePoints ℝ := by
  refine ⟨hv,?_⟩
  intro x hx y hy seg
  exact p.corner_unique (mem_actives.mp hn).1 (mem_actives.mp hm).1 ne hx hv
    (p.zero_left hn hx hy seg) (mem_actives.mp hn).2
    (p.zero_left hm hx hy seg) (mem_actives.mp hm).2

/-- A point with at most one active label has a genuine nontrivial
two-sided segment through it, preserving all its active equalities. -/
theorem through (p : Polyhedral M b W) (hv : v ∈ range M)
    (hc : (actives W v).card ≤ 1) :
    ∃ x ∈ range M, ∃ y ∈ range M, x ≠ y ∧ v ∈ openSegment ℝ x y ∧
      ∀ n ∈ actives W v, x (ivec n) = 0 ∧ y (ivec n) = 0 := by
  obtain ⟨n,hn,hF⟩ : ∃ n ∈ W, ∀ m ∈ actives W v, m = n := by
    rcases (actives W v).eq_empty_or_nonempty with he | ⟨n,hn⟩
    · obtain ⟨n,hn⟩ := p.nonempty
      exact ⟨n,hn,by simp [he]⟩
    · exact ⟨n,(mem_actives.mp hn).1,fun _ hm => Finset.card_le_one.mp hc _ hm _ hn⟩
  obtain ⟨_,u,hu,w,hw,diff,hun,hwn⟩ := ((p.labels _).mp hn).1
  have hlev : ∀ y ∈ range M, y b = 1/2 := by rw [p.normalized]; exact fun _ hy => hy.1
  let d := w - u
  have hd : d ≠ 0 := sub_ne_zero.mpr diff
  have hb : d b = 0 := sub_eq_zero.mpr ((hlev w hw).trans (hlev u hu).symm)
  have dn : d (ivec n) = 0 := sub_eq_zero.mpr (hwn.trans hun.symm)
  let f (t : ℝ) := v + t • d
  have eq (t : ℝ) (a : E 3) : f t a = v a + t * d a := rfl
  have act (t : ℝ) (m : Z 3) (hm : m ∈ actives W v) : f t (ivec m) = 0 := by
    rw [eq,(mem_actives.mp hm).2,hF m hm,dn,mul_zero,add_zero]
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ range M := by
    have hstrict : v ∈ strict (W \ actives W v) := by
      intro m hm
      obtain ⟨mem,out⟩ := Finset.mem_sdiff.mp hm
      exact lt_of_le_of_ne (((p.labels _).mp mem).2 _ hv)
        (fun he => out (mem_actives.mpr ⟨mem,he.symm⟩))
    have hf : Continuous f := by unfold f; fun_prop
    have hnear : ∀ᶠ t in 𝓝 (0:ℝ), f t ∈ strict (W \ actives W v) :=
      hf.continuousAt ((open_strict _).mem_nhds (by simpa [f] using hstrict))
    filter_upwards [hnear] with t hy
    rw [p.normalized]
    refine ⟨by rw [eq,hb,hlev v hv,mul_zero,add_zero],?_⟩
    intro m hm
    by_cases h : m ∈ actives W v
    · exact (act t m h).ge
    · exact (hy _ (Finset.mem_sdiff.mpr ⟨hm,h⟩)).le
  have hneg : ∀ᶠ t in 𝓝 (0:ℝ), f (-t) ∈ range M :=
    (continuous_neg.tendsto (0:ℝ)).eventually (by rw [neg_zero]; exact ht)
  obtain ⟨t,⟨htp,htn⟩,ht'⟩ := ((ht.and hneg).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and self_mem_nhdsWithin |>.exists
  have tp : 0 < t := ht'
  refine ⟨f t,htp,f (-t),htn,?_,?_,fun m hm => ⟨act t m hm,act (-t) m hm⟩⟩
  · intro h
    have hs : t • d = (-t) • d := add_left_cancel h
    exact (neg_lt_self tp).ne (smul_left_injective ℝ hd hs.symm)
  · have h : f (-t) = v - t • d := by
      ext u
      rw [eq]
      change v u + -t * d u = v u - t * d u
      ring
    rw [h]
    exact mem_openSegment_add_sub v (t • d)

theorem vertex_iff (p : Polyhedral M b W) (hv : v ∈ range M)
    (hc : (actives W v).card ≤ 2) :
    v ∈ (range M).extremePoints ℝ ↔ (actives W v).card = 2 := by
  constructor
  · intro he
    by_contra h
    obtain ⟨x,hx,y,hy,ne,seg,_⟩ := p.through hv (by omega)
    obtain ⟨a,c⟩ := (mem_extremePoints.mp he).2 _ hx _ hy seg
    exact ne (a.trans c.symm)
  · intro h
    obtain ⟨n,m,ne,eq⟩ := Finset.card_eq_two.mp h
    exact p.vertex hv (by simp [eq]) (by simp [eq]) ne

theorem side_iff (p : Polyhedral M b W) (hn : n ∈ W) (hv : v ∈ range M) :
    v ∈ openSide (range M) n ↔ actives W v = {n} := by
  constructor
  · rintro ⟨⟨_,hvn⟩,x,hx,y,hy,ne,seg⟩
    have nh := mem_actives.mpr ⟨hn,hvn⟩
    ext m
    rw [Finset.mem_singleton]
    refine ⟨fun hm => ?_, fun eq => eq.symm ▸ nh⟩
    by_contra diff
    have he := p.vertex hv hm nh diff
    obtain ⟨a,c⟩ := (mem_extremePoints.mp he).2 _ hx.1 _ hy.1 seg
    exact ne (a.trans c.symm)
  · intro he
    have nh : n ∈ actives W v := by simp [he]
    obtain ⟨x,hx,y,hy,ne,seg,act⟩ := p.through hv (by simp [he])
    exact ⟨⟨hv,(mem_actives.mp nh).2⟩,x,⟨hx,(act n nh).1⟩,y,⟨hy,(act n nh).2⟩,ne,seg⟩

#check vertex_iff
#print axioms vertex_iff
#check side_iff
#print axioms side_iff
end Polyhedral
end Geo
