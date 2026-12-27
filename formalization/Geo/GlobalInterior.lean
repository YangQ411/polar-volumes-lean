import Geo.GlobalLabel

/-! A full-dimensional chart gives interior, and interior detects the
strict inequalities for all genuine supporting labels. -/
open Set P2B P3A Filter Topology
noncomputable section
namespace Geo

variable {K O : Set P6.Dual} {b : E 3} {z : P6.Dual} {W : Finset (Z 3)}

def strict (W : Finset (Z 3)) : Set P6.Dual :=
  {v | ∀ n ∈ W, 0 < v (ivec n)}

theorem open_strict (W : Finset (Z 3)) : IsOpen (strict W) := by
  have eq : strict W = ⋂ n ∈ W, {v : P6.Dual | 0 < v (ivec n)} := by
    ext v
    simp [strict]
  rw [eq]
  exact isOpen_biInter_finset fun _ _ => isOpen_lt continuous_const (by fun_prop)

/-- Radial projection is continuous near every point of the normalized
plane, even for a nonintegral b. -/
theorem hull_interior (hz : z b = 1/2)
    (h : K ∈ 𝓝[{v : P6.Dual | v b = 1/2}] z) :
    z ∈ interior (hull K) := by
  let t (v : P6.Dual) := 2 * v b
  have ht : Continuous t := by unfold t; fun_prop
  have t1 : t z = 1 := by unfold t; rw [hz]; norm_num
  let f (v : P6.Dual) := (t v)⁻¹ • v
  have hf : ContinuousAt f z :=
    (ht.continuousAt.inv₀ (by rw [t1]; norm_num)).smul continuousAt_id
  have fz : f z = z := by simp [f,t1]
  have pos : ∀ᶠ v in 𝓝 z, 0 < t v :=
    ht.continuousAt.eventually (lt_mem_nhds (by rw [t1]; norm_num : 0 < t z))
  obtain ⟨U,hU,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  have hfU : ∀ᶠ v in 𝓝 z, f v ∈ U := hf.eventually (show U ∈ 𝓝 (f z) by rwa [fz])
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [pos,hfU] with v hv hu
  refine ⟨t v,hv.le,f v,sub ⟨hu,?_⟩,smul_inv_smul₀ hv.ne' v⟩
  change (t v)⁻¹ * v b = 1/2
  have e : t v = 2 * v b := rfl
  field_simp
  linarith

theorem interior_chart (ho : IsOpen O) (hz : z ∈ O ∩ slice b W)
    (hs : z ∈ strict W) (hi : O ∩ slice b W ⊆ K) :
    K ∈ 𝓝[{v : P6.Dual | v b = 1/2}] z ∧ z ∈ interior (hull K) := by
  have h : K ∈ 𝓝[{v : P6.Dual | v b = 1/2}] z := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨O ∩ strict W,(ho.inter (open_strict W)).mem_nhds ⟨hz.1,hs⟩,?_⟩
    exact fun v hv => hi ⟨hv.1.1,hv.2,fun n hn => (hv.1.2 n hn).le⟩
  exact ⟨h,hull_interior hz.2.1 h⟩

theorem interior_positive {n : Z 3} (hz : z ∈ interior K) (p : Primitive n)
    (hs : ∀ v ∈ K, 0 ≤ v (ivec n)) : 0 < z (ivec n) := by
  have hi : ∃ i, ivec n i ≠ 0 := by
    by_contra! h
    exact primitive_nonzero p (funext h)
  obtain ⟨i,hi⟩ := hi
  let d : P6.Dual := (ivec n i) • ContinuousLinearMap.proj i
  have hd : 0 < d (ivec n) := mul_self_pos.mpr hi
  let f (t : ℝ) := z - t • d
  have hc : Continuous f := by unfold f; fun_prop
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ K := by
    apply mem_nhdsWithin_of_mem_nhds
    exact hc.continuousAt (show K ∈ 𝓝 (f 0) by
      simpa [f] using mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨t,ht,hm⟩ := (hh.and self_mem_nhdsWithin).exists
  have hp : 0 < t := hm
  have h : 0 ≤ z (ivec n) - t * d (ivec n) := hs _ ht
  exact lt_of_lt_of_le (mul_pos hp hd) (sub_nonneg.mp h)

theorem interior_iff_strict (prim : ∀ n ∈ W, Primitive n) :
    interior {v | positive W v} = strict W := by
  ext v
  constructor
  · exact fun hv n hn => interior_positive hv (prim n hn) (fun _ h => h n hn)
  · have sub : strict W ⊆ {v | positive W v} := fun _ h n hn => (h n hn).le
    exact fun hv => interior_maximal sub (open_strict W) hv

#check interior_chart
#print axioms interior_chart
#check interior_iff_strict
#print axioms interior_iff_strict
end Geo
