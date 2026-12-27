import Geo.GlobalChart

/-! Compactness, convexity and the exact local images give the finite
half-space description. The finite family is chosen on the original link. -/
open Set P2B P3A Filter Topology
noncomputable section
namespace Geo

def positive (W : Finset (Z 3)) (v : P6.Dual) : Prop :=
  ∀ n ∈ W, 0 ≤ v (ivec n)

def slice (b : E 3) (W : Finset (Z 3)) : Set P6.Dual :=
  {v | v b = 1/2 ∧ positive W v}

theorem convex_slice (b : E 3) (W : Finset (Z 3)) :
    Convex ℝ (slice b W) := by
  intro x hx y hy a c ha hc hac
  constructor
  · change a * x b + c * y b = 1/2
    rw [hx.1,hy.1,← add_mul,hac,one_mul]
  · exact fun n hn => add_nonneg (mul_nonneg ha (hx.2 n hn)) (mul_nonneg hc (hy.2 n hn))

/-- A genuine wall contains two different points of the actual section. -/
def Genuine (K : Set P6.Dual) (n : Z 3) : Prop :=
  Primitive n ∧ ∃ x ∈ K, ∃ y ∈ K, y ≠ x ∧ x (ivec n) = 0 ∧ y (ivec n) = 0

variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]

/-- The inequalities are precisely the lower bounds in coordinates
centered at x. Strict upper bounds and free directions go into O. -/
def WallCharts (M : Y → P6.Dual) (b : E 3) : Prop :=
  ∀ x, ∃ (U : Set Y) (O : Set P6.Dual) (W : Finset (Z 3)),
    x ∈ U ∧ IsOpen U ∧ IsOpen O ∧ M '' U = O ∩ slice b W ∧
    ∀ n ∈ W, Primitive n ∧ M x (ivec n) = 0 ∧
      ∃ y ∈ U, M y ≠ M x ∧ M y (ivec n) = 0

variable {M : Y → P6.Dual} {b : E 3}

/-- The compact set K is relatively open in a convex candidate S.
Nonemptiness and relative closedness force equality. -/
theorem fill_slice {K S O : Set P6.Dual} (hk : IsCompact K) (ne : K.Nonempty)
    (hs : Convex ℝ S) (sub : K ⊆ S) (cov : K ⊆ O)
    (ho : IsOpen O) (inside : O ∩ S ⊆ K) : K = S := by
  refine Subset.antisymm sub ?_
  intro z hz
  by_contra h
  obtain ⟨x,hx⟩ := ne
  have cover : S ⊆ O ∪ Kᶜ := fun y _ => or_iff_not_imp_right.mpr
    (fun hy => cov (not_not.mp hy))
  obtain ⟨v,hv,hO,hn⟩ := hs.isPreconnected O Kᶜ ho hk.isClosed.isOpen_compl cover
    ⟨x,sub hx,cov hx⟩ ⟨z,hz,h⟩
  exact hn (inside ⟨hO,hv⟩)

theorem Global.walls [CompactSpace Y] [Nonempty Y] (h : Global M)
    (level : ∀ y, M y b = 1/2) (a : WallCharts M b) :
    ∃ W : Finset (Z 3), range M = slice b W ∧ ∀ n ∈ W, Genuine (range M) n := by
  classical
  choose U O F hx ho hO him hf using a
  obtain ⟨I,cover⟩ := CompactSpace.elim_nhds_subcover U (fun x => (ho x).mem_nhds (hx x))
  let W := I.biUnion F
  have val (i : Y) {n : Z 3} (hn : n ∈ F i) : ∀ v ∈ range M, 0 ≤ v (ivec n) := by
    apply h.support ((ho i).mem_nhds (hx i)) (hf i n hn).2.1
    intro y hy
    have hm : M y ∈ O i ∩ slice b (F i) := him i ▸ mem_image_of_mem M hy
    exact hm.2.2 n hn
  refine ⟨W,?_,?_⟩
  · refine fill_slice h.compact (range_nonempty M) (convex_slice b W) ?_
      (O := ⋃ i ∈ I, O i) ?_ (isOpen_iUnion fun i => isOpen_iUnion fun _ => hO i) ?_
    · rintro _ ⟨y,rfl⟩
      refine ⟨level y,fun n hn => ?_⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hn
      exact val i hi _ (mem_range_self y)
    · rintro _ ⟨y,rfl⟩
      have hy : y ∈ ⋃ i ∈ I, U i := by rw [cover]; trivial
      obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp hy
      have hm := mem_image_of_mem M hyi
      rw [him] at hm
      exact mem_iUnion₂.mpr ⟨i,hi,hm.1⟩
    · rintro v ⟨hv,hv'⟩
      obtain ⟨i,hi,hvi⟩ := mem_iUnion₂.mp hv
      apply image_subset_range M (U i)
      rw [him]
      exact ⟨hvi,hv'.1,fun n hn => hv'.2 n (Finset.mem_biUnion.mpr ⟨i,hi,hn⟩)⟩
  · intro n hn
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨hp,hz,y,_,hne,hy⟩ := hf i n hi
    exact ⟨hp,_,mem_range_self i,_,mem_range_self y,hne,hz,hy⟩

#check Global.walls
#print axioms Global.walls
end Geo
