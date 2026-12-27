import Geo.GlobalIncidence
import Geo.GlobalCone

/-! A single reusable endpoint for normalized global geometry. The local
inputs are the pointwise orbit charts, together with a strict point
in one of the chart boxes. -/
open Set P2B P3A Filter Topology
noncomputable section
namespace Geo

variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {M : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}

/-- The cone includes the apex. The normalized image lies at level 1/2.
All supporting forms meeting the section at two or more distinct points
are covered, including forms with arbitrary real coefficients. -/
structure Polyhedral (M : Y → P6.Dual) (b : E 3) (W : Finset (Z 3)) : Prop where
  link : Global M
  nonempty : W.Nonempty
  normalized : range M = slice b W
  cone : hull (range M) = {v | positive W v}
  closed : IsClosed (hull (range M))
  convex : Convex ℝ (hull (range M))
  pointed : ∀ v ∈ hull (range M), -v ∈ hull (range M) → v = 0
  reeb : ∀ v ∈ hull (range M), v ≠ 0 → 0 < v b
  full : ∃ z ∈ range M, range M ∈ 𝓝[{v : P6.Dual | v b = 1/2}] z ∧
    z ∈ interior (hull (range M))
  interiorCone : interior (hull (range M)) = strict W
  interiorLink : ∀ v ∈ range M, range M ∈ 𝓝[{w : P6.Dual | w b = 1/2}] v ↔ v ∈ strict W
  labels : ∀ n, n ∈ W ↔ Genuine (range M) n ∧ ∀ v ∈ range M, 0 ≤ v (ivec n)
  irredundant : ∀ n ∈ W, ∃ p ∈ range M, p (ivec n) = 0 ∧ p ∈ strict (W.erase n) ∧
    ∃ q ∈ slice b (W.erase n), q (ivec n) < 0
  active : ∀ x (g : Germ M b x) n, n ∈ g.W ↔ n ∈ W ∧ M x (ivec n) = 0
  supports : ∀ u : E 3, u ≠ 0 → (∀ v ∈ range M, 0 ≤ v u) →
    ∀ x ∈ range M, ∀ y ∈ range M, x ≠ y → x u = 0 → y u = 0 →
    ∃ n ∈ W, x (ivec n) = 0 ∧ y (ivec n) = 0 ∧ ∃ a : ℝ, 0 < a ∧ a • ivec n = u

theorem support_strict {K : Set P6.Dual} {z : P6.Dual} {u : E 3}
    (hz : z ∈ K) (hi : z ∈ interior (hull K)) (hu : u ≠ 0)
    (side : ∀ v ∈ K, 0 ≤ v u) : 0 < z u := by
  have hh : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨i,h⟩ := hh
  let d : P6.Dual := u i • ContinuousLinearMap.proj i
  have hd : 0 < d u := mul_self_pos.mpr h
  exact lt_of_le_of_ne (side z hz) (fun e => not_interior side e.symm hd hi)

/-- Sufficient local data: one chart admitting a point away from all its
lower coordinate faces. No global interior or global free orbit is an input. -/
def StrictChart (M : Y → P6.Dual) (b : E 3) : Prop :=
  ∃ (x : Y) (g : Germ M b x), ∃ z ∈ M '' g.U, z ∈ strict g.W

theorem globalModel [T2Space Y] [ContinuousSMul T Y] [CompactSpace Y] [ConnectedSpace Y]
    (hc : Continuous M) (level : ∀ y, M y b = 1/2)
    (chart : ∀ y, Nonempty (Germ M b y)) (pt : StrictChart M b) :
    ∃ W, Polyhedral M b W := by
  obtain ⟨hl,hw⟩ := collect chart
  have h := globalize hc hl
  obtain ⟨x,g,z,hz,hs⟩ := pt
  obtain ⟨hn,hi,W,nw,eq,hh,hint,lab,irr⟩ :=
    wallFamily h level hw g.opened g.region hz hs
  have hm := image_subset_range M g.U hz
  have hk := h.compact
  rw [eq] at hk
  obtain ⟨n,hnw⟩ := nw
  obtain ⟨_,v,hv,w,hw,ne,_⟩ := ((lab n).mp hnw).1
  rw [eq] at hv hw
  have hpos (p : P6.Dual) (hp : p ∈ hull (range M)) : positive W p := by
    rw [hh] at hp
    exact hp
  refine ⟨W,h,⟨n,hnw⟩,eq,hh,?_,?_,?_,?_,⟨z,hm,hn,hi⟩,hint,?_,lab,irr,
    fun _ c => c.active_iff h hi lab,?_⟩
  · rw [hh]
    exact closed_halfspaces W
  · rw [hh]
    exact convex_halfspaces W
  · exact fun p hp hn => pointed hk hw hv ne (hpos _ hp) (hpos _ hn)
  · intro p hp np
    exact lt_of_le_of_ne (nonnegative_reeb hk hw hv ne (hpos _ hp))
      (fun e => np (horizontal hk ⟨v,hv⟩ (hpos _ hp) e.symm))
  · rintro _ ⟨y,rfl⟩
    constructor
    · exact fun hs => hint ▸ hull_interior (level y) hs
    · intro hy
      have hs : M y ∈ slice b W := eq ▸ mem_range_self y
      exact (interior_chart isOpen_univ
        (show M y ∈ univ ∩ slice b W from ⟨trivial,hs⟩) hy
        (by rw [eq]; exact inter_subset_right : univ ∩ slice b W ⊆ range M)).1
  · rintro u hu side _ ⟨y,rfl⟩ q hq diff hy₀ hq₀
    obtain ⟨c⟩ := chart y
    have inz (m : Z 3) (m' : m ∈ c.W) : 0 < z (ivec m) := by
      have hzs : z ∈ strict W := hint ▸ hi
      exact hzs _ ((lab _).mpr (c.inward h m'))
    obtain ⟨m,m',hqm,a,ha,he⟩ := c.real_support h hq diff.symm side hy₀ hq₀
      (support_strict hm hi hu side) inz
    exact ⟨m,(lab _).mpr (c.inward h m'),(c.active m m').2.1,hqm,a,ha,he⟩

#print Polyhedral
#check globalModel
#print axioms globalModel
end Geo
