import Geo.GlobalLabels

/-! Actual stabilizer groups at the three possible strata. The lattice
basis in the two-generator case uses the original integral torus. -/
open Set P2B P3A Filter Topology Module
noncomputable section
namespace Geo

def BasisPair (n m : Z 3) : Prop :=
  ∃ U : (ℤ × Z 2) ≃ₗ[ℤ] Z 3,
    ({n,m} : Finset (Z 3)) = {U (0,coordZ 0),U (0,coordZ 1)}

def WindPair (H : Subgroup T) (n m : Z 3) : Prop :=
  ∀ g : T, g ∈ H ↔ ∃ t s : ℝ, wind n t * wind m s = g

variable {H : Subgroup T} {S : Submodule ℝ (E 3)} {F W : Finset (Z 3)}

theorem pair_group (B : Splitting H S) :
    WindPair H (B.U (0,coordZ 0)) (B.U (0,coordZ 1)) := by
  intro g
  constructor
  · intro hg
    let k : H := ⟨g,hg⟩
    obtain ⟨t,ht⟩ := Circle.exp_surjective (B.e k 0)
    obtain ⟨s,hs⟩ := Circle.exp_surjective (B.e k 1)
    refine ⟨t,s,?_⟩
    rw [← (B.axis_primitive 0).2,← (B.axis_primitive 1).2]
    change (↑(axis B.e 0 (Circle.exp t) * axis B.e 1 (Circle.exp s)) : T) = ↑k
    apply congrArg Subtype.val
    apply B.e.injective
    rw [map_mul]
    funext i
    rw [Pi.mul_apply,B.primitiveRotation,B.primitiveRotation]
    fin_cases i <;> simp [ht,hs]
  · rintro ⟨t,s,rfl⟩
    rw [← (B.axis_primitive 0).2,← (B.axis_primitive 1).2]
    exact H.mul_mem (Subtype.property _) (Subtype.property _)

theorem single_group (B : SideSplit H S) :
    ∀ g : T, g ∈ H ↔ ∃ t, wind (B.U (1,0)) t = g := by
  intro g
  constructor
  · intro hg
    obtain ⟨t,ht⟩ := Circle.exp_surjective (B.e ⟨g,hg⟩)
    exact ⟨t,by rw [← B.axis,ht,B.e.symm_apply_apply]⟩
  · rintro ⟨t,rfl⟩
    rw [← B.axis]
    exact (B.e.symm _).property

theorem OrbitLabels.card_le (h : OrbitLabels H F) : F.card ≤ 2 := by
  rcases h with ⟨rfl,_⟩ | ⟨S,B,rfl⟩ | ⟨S,B,rfl⟩
  · simp
  · simp
  · simp [axes_ne B.U]

theorem OrbitLabels.free (h : OrbitLabels H F) : F = ∅ ↔ H = ⊥ := by
  let : Nontrivial Circle := ⟨_,_,Circle.exp_pi_ne_one⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨S,B,rfl⟩ | ⟨S,B,rfl⟩
  · exact iff_of_true rfl rfl
  · have hn : H ≠ ⊥ := by
      have ht : Nontrivial H := B.e.symm.injective.nontrivial
      intro e
      rw [e] at ht
      exact not_nontrivial_iff_subsingleton.mpr inferInstance ht
    simp [hn]
  · have hn : H ≠ ⊥ := by
      have ht : Nontrivial H := B.e.symm.injective.nontrivial
      intro e
      rw [e] at ht
      exact not_nontrivial_iff_subsingleton.mpr inferInstance ht
    simp [hn]

theorem OrbitLabels.one (h : OrbitLabels H F) {n : Z 3} (eq : F = {n}) :
    Primitive n ∧ ∀ g : T, g ∈ H ↔ ∃ t, wind n t = g := by
  rcases h with ⟨rfl,_⟩ | ⟨S,B,rfl⟩ | ⟨S,B,rfl⟩
  · simp at eq
  · rw [Finset.singleton_inj] at eq
    rw [← eq]
    exact ⟨B.primitive,single_group B⟩
  · have q := congrArg Finset.card eq
    simp [axes_ne B.U] at q

theorem OrbitLabels.two (h : OrbitLabels H F) {n m : Z 3} (ne : n ≠ m)
    (hn : n ∈ F) (hm : m ∈ F) : F = {n,m} ∧ BasisPair n m ∧ WindPair H n m := by
  have eq : F = {n,m} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    · simpa [ne] using h.card_le
  refine ⟨eq,?_⟩
  rcases h with ⟨rfl,_⟩ | ⟨S,B,rfl⟩ | ⟨S,B,rfl⟩
  · simp at hn
  · exact (ne ((Finset.mem_singleton.mp hn).trans (Finset.mem_singleton.mp hm).symm)).elim
  · refine ⟨⟨B.U,eq.symm⟩,?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn hm
    rcases hn with rfl | rfl <;> rcases hm with rfl | rfl
    · exact (ne rfl).elim
    · exact pair_group B
    · intro g
      rw [pair_group B g]
      exact ⟨fun ⟨t,s,he⟩ => ⟨s,t,(mul_comm _ _).trans he⟩,
        fun ⟨s,t,he⟩ => ⟨t,s,(mul_comm _ _).trans he⟩⟩
    · exact (ne rfl).elim

#check OrbitLabels.free
#print axioms OrbitLabels.free
#check OrbitLabels.one
#print axioms OrbitLabels.one
#check OrbitLabels.two
#print axioms OrbitLabels.two
end Geo
