import Geo.GlobalFacets
import Geo.Germ

/-! Equality of the active global labels with those of an arbitrary
centered chart, including charts outside the chosen finite subcover. -/
open Set P2B P3A Filter Topology
noncomputable section
namespace Geo
variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {b : E 3} {M : Y → P6.Dual} {x : Y} {W : Finset (Z 3)}

/-- A supporting form vanishing at an interior point of the cone cannot
take a positive value elsewhere. -/
theorem not_interior {K : Set P6.Dual} {u : E 3} {z p : P6.Dual}
    (side : ∀ v ∈ K, 0 ≤ v u) (hp : p u = 0) (hz : 0 < z u) :
    p ∉ interior (hull K) := by
  intro h
  let f (t : ℝ) := p - t • z
  have hc : Continuous f := by unfold f; fun_prop
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ hull K := by
    apply mem_nhdsWithin_of_mem_nhds
    exact hc.continuousAt (show hull K ∈ 𝓝 (f 0) by
      simpa [f] using mem_interior_iff_mem_nhds.mp h)
  obtain ⟨t,⟨a,ha,y,hy,he⟩,ht⟩ := (hh.and self_mem_nhdsWithin).exists
  have hneg : f t u < 0 := by
    change p u - t * z u < 0
    rw [hp,zero_sub]
    exact neg_neg_of_pos (mul_pos (show 0 < t from ht) hz)
  rw [← he] at hneg
  exact hneg.not_ge (mul_nonneg ha (side y hy))

theorem Germ.inward (g : Germ M b x) (h : Global M) {n : Z 3} (hn : n ∈ g.W) :
    Genuine (range M) n ∧ ∀ v ∈ range M, 0 ≤ v (ivec n) := by
  obtain ⟨p,hz,y,_,hne,hy⟩ := g.active _ hn
  refine ⟨⟨p,_,mem_range_self x,_,mem_range_self y,hne,hz,hy⟩,
    h.support (g.chart.isOpen.mem_nhds g.mem) hz ?_⟩
  intro z hz
  have hm := mem_image_of_mem M hz
  rw [g.region] at hm
  exact hm.2.2 n hn

/-- All real supporting forms through a side, with no assumption that
their coefficients lie in the lattice, correspond to actual local walls. -/
theorem Germ.real_support (g : Germ M b x) (h : Global M)
    {u : E 3} {y z : P6.Dual} (hy : y ∈ range M) (ne : y ≠ M x)
    (side : ∀ v ∈ range M, 0 ≤ v u)
    (hx₀ : M x u = 0) (hy₀ : y u = 0) (hz : 0 < z u)
    (inside : ∀ n ∈ g.W, 0 < z (ivec n)) :
    ∃ n ∈ g.W, y (ivec n) = 0 ∧ ∃ a : ℝ, 0 < a ∧ a • ivec n = u := by
  let f (t : ℝ) := (1-t) • M x + t • y
  have hf : Continuous f := by unfold f; fun_prop
  have hlocal : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ M '' g.U := by
    obtain ⟨V,hV,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (h.nhds (g.chart.isOpen.mem_nhds g.mem))
    have hV' : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ V := by
      apply mem_nhdsWithin_of_mem_nhds
      exact hf.continuousAt (by simpa [f] using hV : V ∈ 𝓝 (f 0))
    filter_upwards [hV',self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t ht hp hq
    exact sub ⟨ht,h.convex (mem_range_self x) hy
      (sub_nonneg.mpr (le_of_lt hq)) (le_of_lt hp) (sub_add_cancel _ _)⟩
  obtain ⟨t,hU,ht⟩ := (hlocal.and self_mem_nhdsWithin).exists
  have ht' : 0 < t := ht
  have form (v : E 3) : f t v = (1-t) * M x v + t * y v := rfl
  have hzero : f t u = 0 := by rw [form,hx₀,hy₀]; ring
  have hne : f t ≠ M x := by
    intro eq
    apply ne
    ext v
    have e := form v
    rw [eq] at e
    apply mul_left_cancel₀ ht'.ne'
    linarith only [e]
  rw [g.region] at hU
  have sub : g.O ∩ slice b g.W ⊆ range M := by rw [← g.region]; exact image_subset_range M g.U
  have exists_n : ∃ n ∈ g.W, f t (ivec n) = 0 := by
    by_contra! he
    have hs : f t ∈ strict g.W := fun n hn =>
      lt_of_le_of_ne (hU.2.2 _ hn) (he n hn).symm
    exact not_interior side hzero hz (interior_chart g.opened hU hs sub).2
  obtain ⟨n,hn,hfn⟩ := exists_n
  have hx := mem_image_of_mem M g.mem
  rw [g.region] at hx
  obtain ⟨pn,hxn,_⟩ := g.active _ hn
  obtain ⟨a,ha⟩ := annihilator_line hx.2.1 hU.2.1 hne.symm
    (primitive_nonzero pn) hxn hfn hx₀ hzero
  refine ⟨n,hn,?_,a,?_,ha⟩
  · rw [form,hxn,mul_zero,zero_add] at hfn
    exact (mul_eq_zero.mp hfn).resolve_left ht'.ne'
  · rw [← ha,map_smul,smul_eq_mul] at hz
    exact pos_of_mul_pos_left hz (inside n hn).le

theorem Germ.active_iff (g : Germ M b x) (h : Global M)
    {z : P6.Dual} (hi : z ∈ interior (hull (range M)))
    (labels : ∀ n, n ∈ W ↔ Genuine (range M) n ∧ ∀ v ∈ range M, 0 ≤ v (ivec n))
    (n : Z 3) : n ∈ g.W ↔ n ∈ W ∧ M x (ivec n) = 0 := by
  have inside (m : Z 3) (hm : m ∈ W) : 0 < z (ivec m) := by
    obtain ⟨gen,side⟩ := (labels _).mp hm
    apply interior_positive hi gen.1
    rintro _ ⟨a,ha,y,hy,rfl⟩
    exact mul_nonneg ha (side _ hy)
  refine ⟨fun hn => ⟨(labels _).mpr (g.inward h hn),(g.active n hn).2.1⟩,?_⟩
  rintro ⟨hn,hxn⟩
  obtain ⟨⟨pn,v,hv,w,hw,ne,hv₀,hw₀⟩,side⟩ := (labels n).mp hn
  have pair : ∃ y ∈ range M, y ≠ M x ∧ y (ivec n) = 0 := by
    by_cases he : v = M x
    · exact ⟨w,hw,he ▸ ne,hw₀⟩
    · exact ⟨v,hv,he,hv₀⟩
  obtain ⟨y,hy,hne,hy₀⟩ := pair
  obtain ⟨m,hm,_,a,ha,eq⟩ := g.real_support h hy hne side hxn hy₀ (inside n hn)
    (fun k hk => inside k ((labels k).mpr (g.inward h hk)))
  rcases primitive_scale (g.active _ hm).1 pn eq with rfl | rfl
  · rw [one_smul] at eq
    rwa [← ivec_inj eq]
  · norm_num at ha

#check Germ.real_support
#print axioms Germ.real_support
#check Germ.active_iff
#print axioms Germ.active_iff
end Geo
