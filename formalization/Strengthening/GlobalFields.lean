import Strengthening.GlobalBase
/-! Fields at the global optimum, including the role of the mass. -/
noncomputable section
namespace Strengthening
open Wach IntermediateField
variable {n : ℕ} [NeZero n]

theorem rat_genuine (q : Fin n → Pt ℚ) (hr : (edgeFrame (realVertices q)).Genuine) :
    (edgeFrame q).Genuine := by
  apply edge_genuine q hr.size
  intro i j hji hj
  have h := side_pos _ hr i j hji hj
  simp only [det,realVertices,Prod.fst_sub,Prod.snd_sub] at h
  unfold det
  simp only [Prod.fst_sub,Prod.snd_sub]
  exact_mod_cast h

theorem area_mem (q : Fin n → Pt ℚ) (z : Pt ℝ) (hp : (edgeFrame (realVertices q)).Genuine)
    (hz : (edgeFrame (realVertices q)).Inside z) :
    ℚ⟮(edgeFrame (realVertices q)).polarArea z⟯ ≤ adjoin ℚ {z.1,z.2} := by
  let P := edgeFrame q
  let R := P.map (algebraMap ℚ ℝ)
  let K := adjoin ℚ ({z.1,z.2} : Set ℝ)
  have hx : z.1 ∈ K := subset_adjoin ℚ _ (by simp)
  have hy : z.2 ∈ K := subset_adjoin ℚ _ (by simp)
  have hsl (i : Fin n) : R.slack z i ∈ K :=
    K.add_mem (K.algebraMap_mem (P.c i)) (K.add_mem
      (K.mul_mem (K.algebraMap_mem (P.w i).1) hx)
      (K.mul_mem (K.algebraMap_mem (P.w i).2) hy))
  have hai (i : Fin n) : R.Ai z i ∈ K := by
    have hk : R.k i ∈ K := by
      rw [show R.k i = algebraMap ℚ ℝ (P.k i) from P.map_k _ i]
      exact K.algebraMap_mem _
    exact K.mul_mem hk (K.prod_mem fun j _ => hsl j)
  rw [Frame.area_formula _ hp z hz,← edge_map]
  apply adjoin_simple_le_iff.mpr
  exact K.div_mem (K.sum_mem fun i _ => hai i)
    (K.mul_mem (by exact_mod_cast K.natCast_mem 2) (K.prod_mem fun j _ => hsl j))

theorem value_mem_iff (K : IntermediateField ℚ ℝ) (v a : ℝ) (ha : a ≠ 0) (hm : a ∈ K) :
    a / (2*v) ∈ K ↔ v ∈ K := by
  have h2 : (2:ℝ) ∈ K := by exact_mod_cast K.natCast_mem 2
  refine ⟨fun h => ?_,fun h => K.div_mem hm (K.mul_mem h2 h)⟩
  have h' := K.div_mem (K.div_mem hm h) h2
  rwa [div_div_cancel₀ ha,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h'

theorem scalar_fields (s v f : ℝ) (hs : 0 < s) (hv : 0 < v) (he : f = s^3 / (2*v)) :
    ℚ⟮f/s^3⟯ = ℚ⟮v⟯ ∧ adjoin ℚ {s,f} = adjoin ℚ {s,v} ∧
    ((∃ a : ℚ, (a : ℝ) = s) → ℚ⟮f⟯ = ℚ⟮v⟯) := by
  subst f
  have norm : s^3 / (2*v) / s^3 = 1 / (2*v) := by field_simp
  have eq (a : ℝ) (ha : a ≠ 0) (hm : ∀ K : IntermediateField ℚ ℝ, a ∈ K) :
      ℚ⟮a/(2*v)⟯ = ℚ⟮v⟯ := by
    apply le_antisymm <;> rw [adjoin_simple_le_iff]
    · exact (value_mem_iff _ v a ha (hm _)).mpr (mem_adjoin_simple_self _ _)
    · exact (value_mem_iff _ v a ha (hm _)).mp (mem_adjoin_simple_self _ _)
  rw [norm]
  refine ⟨eq _ one_ne_zero (fun K => K.one_mem),?_,?_⟩
  · apply le_antisymm <;> apply adjoin_le_iff.mpr <;> intro x hx <;>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx <;> rcases hx with rfl | rfl
    · exact subset_adjoin ℚ _ (by simp)
    · let K := adjoin ℚ ({s,v} : Set ℝ)
      exact (value_mem_iff K _ _ (pow_ne_zero 3 hs.ne')
        (K.pow_mem (subset_adjoin ℚ _ (by simp)) 3)).mpr (subset_adjoin ℚ _ (by simp))
    · exact subset_adjoin ℚ _ (by simp)
    · let K := adjoin ℚ ({s,s^3 / (2*x)} : Set ℝ)
      exact (value_mem_iff K _ _ (pow_ne_zero 3 hs.ne')
        (K.pow_mem (subset_adjoin ℚ _ (by simp)) 3)).mp (subset_adjoin ℚ _ (by simp))
  · rintro ⟨a,rfl⟩
    exact eq _ (pow_ne_zero _ hs.ne') fun K => K.pow_mem (K.algebraMap_mem a) 3

theorem global_fields (q : Fin n → Pt ℚ) (s : ℝ) (z : Pt ℝ)
    (hq : (edgeFrame (realVertices q)).Genuine) (hs : 0 < s)
    (hz : (edgeFrame (realVertices q)).Inside z)
    (hm : IsMinOn (edgeFrame (realVertices q)).polarArea
      {x | (edgeFrame (realVertices q)).Inside x} z)
    (hu : ∀ x, (edgeFrame (realVertices q)).Inside x →
      IsMinOn (edgeFrame (realVertices q)).polarArea
        {y | (edgeFrame (realVertices q)).Inside y} x → x = z) :
    FieldResult q s z := by
  have h := II2_global _ s z hq hs hz hm hu
  obtain ⟨ht,hu'⟩ := II1_fields q (rat_genuine q hq) s hs z hz
  obtain ⟨hf,hpair,hr⟩ := scalar_fields s _ _ hs (area_positive hq hz) h.2.2.2.2.1
  refine ⟨ht,hu',hf,area_mem q z hq hz,hpair,fun hrat => ⟨?_,hr hrat⟩⟩
  rw [hu',← Set.singleton_union,IntermediateField.adjoin_union]
  apply sup_eq_right.mpr
  apply adjoin_simple_le_iff.mpr
  obtain ⟨a,rfl⟩ := hrat
  exact IntermediateField.algebraMap_mem _ a

end Strengthening
