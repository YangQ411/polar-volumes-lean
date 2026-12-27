import Geo.GlobalInterior

/-! The finite wall description has neither omitted genuine primitive
walls nor redundant inequalities. -/
open Set P2B P3A Filter Topology
noncomputable section
namespace Geo

variable {b : E 3} {W : Finset (Z 3)} {n : Z 3} {z : P6.Dual}

/-- The midpoint of a genuine wall segment is strictly inside all
different supporting half-spaces. Move outwards from that midpoint. -/
theorem exposed (prim : ∀ m ∈ W, Primitive m) (hz : z ∈ slice b W)
    (gen : Genuine (slice b W) n) (pos : 0 < z (ivec n)) :
    ∃ p ∈ slice b W, p (ivec n) = 0 ∧ p ∈ strict (W.erase n) ∧
    ∃ q ∈ slice b (W.erase n), q (ivec n) < 0 := by
  obtain ⟨pn,x,hx,y,hy,ne,hxn,hyn⟩ := gen
  let p := (1/2 : ℝ) • x + (1/2 : ℝ) • y
  have hp : p ∈ slice b W :=
    convex_slice b W hx hy (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)
  have form (u : E 3) : p u = 1/2 * x u + 1/2 * y u := rfl
  have hpn : p (ivec n) = 0 := by rw [form,hxn,hyn]; ring
  have sp : p ∈ strict (W.erase n) := by
    intro m hm
    obtain ⟨diff,mem⟩ := Finset.mem_erase.mp hm
    have hm₀ := hx.2 _ mem
    have hm₁ := hy.2 _ mem
    apply lt_of_le_of_ne (hp.2 _ mem)
    intro he
    rw [form] at he
    exact diff (label_unique hx.1 hy.1 ne.symm pn (prim _ mem) hxn hyn
      (by linarith only [he,hm₀,hm₁]) (by linarith only [he,hm₀,hm₁]) pos (hz.2 _ mem)).symm
  let f (t : ℝ) := (1+t) • p - t • z
  have hf : Continuous f := by unfold f; fun_prop
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ strict (W.erase n) := by
    apply mem_nhdsWithin_of_mem_nhds
    exact hf.continuousAt ((open_strict _).mem_nhds (by simpa [f] using sp : f 0 ∈ strict (W.erase n)))
  obtain ⟨t,hs,ht'⟩ := (ht.and self_mem_nhdsWithin).exists
  have tp : 0 < t := ht'
  refine ⟨p,hp,hpn,sp,f t,⟨?_,fun m hm => (hs m hm).le⟩,?_⟩
  · change (1+t) * p b - t * z b = 1/2
    rw [hp.1,hz.1]
    ring
  · change (1+t) * p (ivec n) - t * z (ivec n) < 0
    rw [hpn,mul_zero,zero_sub]
    exact neg_neg_of_pos (mul_pos tp pos)

/-- Every integral primitive supporting label whose section contains
a nontrivial segment occurs in the finite family. -/
theorem all_labels (hg : ∀ m ∈ W, Genuine (slice b W) m)
    (hz : z ∈ slice b W) (hz' : z ∈ strict W) :
    n ∈ W ↔ Genuine (slice b W) n ∧ ∀ v ∈ slice b W, 0 ≤ v (ivec n) := by
  refine ⟨fun hn => ⟨hg _ hn,fun _ hv => hv.2 n hn⟩,?_⟩
  rintro ⟨gen,side⟩
  have hi := (interior_chart isOpen_univ (show z ∈ univ ∩ slice b W from ⟨trivial,hz⟩)
    hz' inter_subset_right).2
  have hzh : 0 < z (ivec n) := by
    apply interior_positive hi gen.1
    rintro _ ⟨t,ht,v,hv,rfl⟩
    exact mul_nonneg ht (side _ hv)
  obtain ⟨_,_,_,_,q,hq,neg⟩ := exposed (fun m hm => (hg m hm).1) hz gen hzh
  by_contra hn
  rw [Finset.erase_eq_of_notMem hn] at hq
  exact neg.not_ge (side q hq)

/-- In one theorem, the normalized and homogeneous half-spaces,
strict interior, all genuine primitive supports, and witnesses to
irredundancy in the normalized plane and hence also on the cone. -/
theorem wallFamily {Y : Type*} [TopologicalSpace Y] [MulAction T Y] [CompactSpace Y]
    [Nonempty Y] {M : Y → P6.Dual} (h : Global M) (level : ∀ y, M y b = 1/2)
    (a : WallCharts M b)
    {U : Set Y} {O : Set P6.Dual} {F : Finset (Z 3)}
    (ho : IsOpen O) (im : M '' U = O ∩ slice b F)
    (hz : z ∈ M '' U) (hs : z ∈ strict F) :
    range M ∈ 𝓝[{v : P6.Dual | v b = 1/2}] z ∧
    z ∈ interior (hull (range M)) ∧
    ∃ W : Finset (Z 3), W.Nonempty ∧ range M = slice b W ∧
      hull (range M) = {v | positive W v} ∧ interior (hull (range M)) = strict W ∧
      (∀ n, n ∈ W ↔ Genuine (range M) n ∧ ∀ v ∈ range M, 0 ≤ v (ivec n)) ∧
      (∀ n ∈ W, ∃ p ∈ range M, p (ivec n) = 0 ∧ p ∈ strict (W.erase n) ∧
        ∃ q ∈ slice b (W.erase n), q (ivec n) < 0) := by
  have hsub : O ∩ slice b F ⊆ range M := by rw [← im]; exact image_subset_range M U
  obtain ⟨hn,hi⟩ := interior_chart ho (im ▸ hz : z ∈ O ∩ slice b F) hs hsub
  obtain ⟨W,nw,eq,hg,hh,_⟩ := h.halfspaces level a
  have prim (m : Z 3) (hm : m ∈ W) := (hg m hm).1
  have int : interior (hull (range M)) = strict W := by rw [hh,interior_iff_strict prim]
  refine ⟨hn,hi,W,nw,eq,hh,int,?_⟩
  have hzw : z ∈ strict W := int ▸ hi
  have hzs : z ∈ slice b W := eq ▸ image_subset_range M U hz
  rw [eq] at hg ⊢
  exact ⟨fun _ => all_labels hg hzs hzw, fun _ hn => exposed prim hzs (hg _ hn) (hzw _ hn)⟩

#check wallFamily
#print axioms wallFamily
end Geo
