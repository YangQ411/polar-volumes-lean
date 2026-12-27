import Geo.GlobalWalls

/-! The cone with apex is recovered without imposing a rationality condition
on the Reeb vector or adding a spurious Reeb half-space. -/
open Set P2B P3A Filter Topology
noncomputable section
namespace Geo

def hull (K : Set P6.Dual) : Set P6.Dual :=
  {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ K, t • y = v}

variable {W : Finset (Z 3)} {b : E 3} {v w : P6.Dual}

theorem positive.smul (hv : positive W v) {a : ℝ} (ha : 0 ≤ a) : positive W (a • v) :=
  fun n hn => mul_nonneg ha (hv n hn)

theorem positive.add (hv : positive W v) (hw : positive W w) : positive W (v + w) :=
  fun n hn => add_nonneg (hv n hn) (hw n hn)

/-- A horizontal feasible vector translates the entire compact section
into itself. Maximize each evaluation to see that the vector vanishes. -/
theorem horizontal (hk : IsCompact (slice b W)) (ne : (slice b W).Nonempty)
    (hv : positive W v) (hz : v b = 0) : v = 0 := by
  have le (u : E 3) : v u ≤ 0 := by
    have hc : Continuous (fun y : P6.Dual => y u) := by fun_prop
    obtain ⟨y,hy,hm⟩ := hk.exists_isMaxOn ne hc.continuousOn
    have hs : y + v ∈ slice b W := by
      refine ⟨?_,hy.2.add hv⟩
      change y b + v b = _
      rw [hy.1,hz,add_zero]
    have h : y u + v u ≤ y u := hm hs
    exact (add_le_iff_nonpos_right _).mp h
  ext u
  have hu := le (-u)
  rw [map_neg,neg_nonpos] at hu
  exact le_antisymm (le u) hu

/-- A point of negative Reeb evaluation would force the normalized section
to be a singleton. Two distinct values therefore suffice to rule it out. -/
theorem nonnegative_reeb (hk : IsCompact (slice b W))
    {x y : P6.Dual} (hx : x ∈ slice b W) (hy : y ∈ slice b W) (hne : x ≠ y)
    (hv : positive W v) : 0 ≤ v b := by
  by_contra! hn
  let a := -(2 * v b)
  have ha : 0 < a := neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) hn)
  have eq (z : P6.Dual) (hz : z ∈ slice b W) : v + a • z = 0 := by
    apply horizontal hk ⟨x,hx⟩ (hv.add (hz.2.smul ha.le))
    change v b + a * z b = 0
    rw [hz.1]
    unfold a
    ring
  exact hne ((smul_right_inj ha.ne').mp (add_left_cancel ((eq x hx).trans (eq y hy).symm)))

theorem homogeneous (hk : IsCompact (slice b W))
    {x y : P6.Dual} (hx : x ∈ slice b W) (hy : y ∈ slice b W) (hne : x ≠ y) :
    hull (slice b W) = {v | positive W v} := by
  ext v
  constructor
  · rintro ⟨t,ht,z,hz,rfl⟩
    exact hz.2.smul ht
  · intro hv
    obtain hz | hp := (nonnegative_reeb hk hx hy hne hv).eq_or_lt
    · exact ⟨0,le_rfl,x,hx,(zero_smul ℝ x).trans (horizontal hk ⟨x,hx⟩ hv hz.symm).symm⟩
    · let a := 2 * v b
      have ha : 0 < a := mul_pos (by norm_num) hp
      refine ⟨a,ha.le,a⁻¹ • v,⟨?_,positive.smul hv (inv_pos.mpr ha).le⟩,smul_inv_smul₀ ha.ne' v⟩
      change a⁻¹ * v b = 1/2
      unfold a
      field_simp

theorem pointed (hk : IsCompact (slice b W))
    {x y : P6.Dual} (hx : x ∈ slice b W) (hy : y ∈ slice b W) (hne : x ≠ y)
    (hv : positive W v) (hn : positive W (-v)) : v = 0 := by
  apply horizontal hk ⟨x,hx⟩ hv
  have hm := nonnegative_reeb hk hx hy hne hn
  change 0 ≤ -(v b) at hm
  exact le_antisymm (neg_nonneg.mp hm) (nonnegative_reeb hk hx hy hne hv)

theorem closed_halfspaces (W : Finset (Z 3)) :
    IsClosed {v | positive W v} := by
  have eq : {v | positive W v} = ⋂ n ∈ W, {v : P6.Dual | 0 ≤ v (ivec n)} := by
    ext v
    simp [positive]
  rw [eq]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const
    (by fun_prop)

theorem convex_halfspaces (W : Finset (Z 3)) : Convex ℝ {v | positive W v} := by
  intro x hx y hy a c ha hc _
  exact positive.add (positive.smul hx ha) (positive.smul hy hc)

/-- An empty family would force the whole affine slice to be compact.
Then evaluation at b would inject the three dimensional dual into ℝ. -/
theorem walls_nonempty (hk : IsCompact (slice b W)) (ne : (slice b W).Nonempty) :
    W.Nonempty := by
  by_contra hn
  let f : P6.Dual →ₗ[ℝ] ℝ := {
    toFun v := v b
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro v hv
    exact horizontal hk ne (fun n h => (hn ⟨n,h⟩).elim) hv
  have hd := LinearMap.finrank_le_finrank_of_injective hi
  let e : (E 3 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] P6.Dual := LinearMap.toContinuousLinearMap
  rw [← e.finrank_eq, Module.finrank_linearMap] at hd
  simp [E] at hd

/-- A complete homogeneous description from the compact link and its charts.
No a priori assumption of two distinct values is needed. -/
theorem Global.halfspaces {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
    [CompactSpace Y] [Nonempty Y] {M : Y → P6.Dual} (h : Global M)
    (level : ∀ y, M y b = 1/2) (a : WallCharts M b) :
    ∃ W : Finset (Z 3), W.Nonempty ∧ range M = slice b W ∧
      (∀ n ∈ W, Genuine (range M) n) ∧
      hull (range M) = {v | positive W v} ∧ IsClosed (hull (range M)) ∧
      Convex ℝ (hull (range M)) ∧
      (∀ v ∈ hull (range M), -v ∈ hull (range M) → v = 0) ∧
      (∀ v ∈ hull (range M), v ≠ 0 → 0 < v b) := by
  obtain ⟨W,eq,hg⟩ := h.walls level a
  have hk := h.compact
  have ne := range_nonempty M
  rw [eq] at hk ne
  have nw := walls_nonempty hk ne
  obtain ⟨n,hn⟩ := nw
  obtain ⟨_,x,hx,y,hy,hne,_⟩ := hg n hn
  rw [eq] at hx hy
  refine ⟨W,⟨n,hn⟩,eq,hg,?_⟩
  rw [eq,homogeneous hk hy hx hne]
  refine ⟨rfl,closed_halfspaces W,convex_halfspaces W,
    fun _ hv hn => pointed hk hy hx hne hv hn,?_⟩
  intro v hv nz
  exact lt_of_le_of_ne (nonnegative_reeb hk hy hx hne hv)
    (fun hz => nz (horizontal hk ne hv hz.symm))

/-- The set obtained by adjoining zero to the actual moment image is the
nonnegative hull. The hypotheses express the positive radial product and
degree-two homogeneity only. -/
theorem hull_eq_insert {Y X : Type*} [Nonempty Y] {M : Y → P6.Dual}
    (μ : X → P6.Dual) (r : X → ℝ) (pr : X → Y)
    (onto : ∀ s : ℝ, 0 < s → ∀ y, ∃ x, r x = s ∧ pr x = y)
    (hom : ∀ x, μ x = r x ^ 2 • M (pr x)) :
    hull (range M) = insert 0 (range μ) := by
  ext v
  constructor
  · rintro ⟨a,ha,_,⟨y,rfl⟩,rfl⟩
    obtain rfl | h := ha.eq_or_lt
    · exact Or.inl (zero_smul ℝ _)
    · obtain ⟨x,hx,hp⟩ := onto (Real.sqrt a) (Real.sqrt_pos.mpr h) y
      exact Or.inr ⟨x,by rw [hom,hx,hp,Real.sq_sqrt ha]⟩
  · rintro (rfl | ⟨x,rfl⟩)
    · obtain ⟨y⟩ := ‹Nonempty Y›
      exact ⟨0,le_rfl,M y,mem_range_self y,zero_smul ℝ _⟩
    · exact ⟨_,sq_nonneg (r x),_,mem_range_self (pr x),(hom x).symm⟩

#check Global.halfspaces
#print axioms Global.halfspaces
#check hull_eq_insert
#print axioms hull_eq_insert
#check horizontal
#print axioms horizontal
#check nonnegative_reeb
#print axioms nonnegative_reeb
#check homogeneous
#print axioms homogeneous
#check pointed
#print axioms pointed
#check closed_halfspaces
#print axioms closed_halfspaces
end Geo
