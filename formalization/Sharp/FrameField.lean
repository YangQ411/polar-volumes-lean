import Sharp.Base
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! A generating tuple of the same finite size in the rational function field
is a transcendence basis and the resulting substitution is an automorphism. -/

noncomputable section
namespace Sharp

open MvPolynomial RoundTwo.Gen

variable {m : ℕ}

theorem generic_aeval :
    (aeval (generic m) : Params m →ₐ[ℚ] K m) =
      IsScalarTower.toAlgHom ℚ (Params m) (K m) := by
  ext i
  simp [generic]

theorem generic_independent : AlgebraicIndependent ℚ (generic m) := by
  rw [algebraicIndependent_iff_injective_aeval, generic_aeval]
  exact IsFractionRing.injective (Params m) (K m)

theorem generic_top : IntermediateField.adjoin ℚ (Set.range (generic m)) = ⊤ := by
  refine top_le_iff.mp ?_
  intro z _
  obtain ⟨u,v,_,hz⟩ := IsFractionRing.div_surjective (Params m) z
  rw [IntermediateField.mem_adjoin_range_iff, generic_aeval]
  exact ⟨u,v,hz.symm⟩

def SubstitutionEquiv (f : Param m (K m)) : Prop :=
    AlgebraicIndependent ℚ f ∧
    Function.Injective (aeval f : Params m →ₐ[ℚ] K m) ∧
    ∃ e : K m ≃+* K m, ∀ i, e (generic m i) = f i

theorem generated_equiv (f : Param m (K m))
    (h : ∀ i, generic m i ∈ IntermediateField.adjoin ℚ (Set.range f)) :
    SubstitutionEquiv f := by
  have ht : IntermediateField.adjoin ℚ (Set.range f) = ⊤ := by
    apply top_le_iff.mp
    rw [← generic_top (m := m)]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have hmem (z : K m) : z ∈ IntermediateField.adjoin ℚ (Set.range f) := by
    rw [ht]
    trivial
  let R := Algebra.adjoin ℚ (Set.range f)
  let : IsFractionRing R (K m) := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨x,hx,y,hy,hxy⟩ := IntermediateField.mem_adjoin_iff_div.mp (hmem z)
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,hxy⟩
  let : Algebra.IsAlgebraic R (K m) := IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  have ai : AlgebraicIndependent ℚ f :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ f
      (generic_independent (m := m)).cardinalMk_le_trdeg).1
  let g := (aeval f : Params m →ₐ[ℚ] K m).toRingHom
  have gi : Function.Injective g := ai
  let e : K m →+* K m := IsFractionRing.lift gi
  have he (p : Params m) : e (algebraMap _ _ p) = aeval f p :=
    IsFractionRing.lift_algebraMap gi p
  have hs : Function.Surjective e := by
    intro z
    obtain ⟨u,v,hz⟩ := (IntermediateField.mem_adjoin_range_iff ℚ f z).mp (hmem z)
    refine ⟨algebraMap _ _ u / algebraMap _ _ v, ?_⟩
    rw [map_div₀,he,he,hz]
  refine ⟨ai,gi,RingEquiv.ofBijective e ⟨e.injective,hs⟩,?_⟩
  intro i
  change e (algebraMap (Params m) (K m) (X i)) = f i
  rw [he,aeval_X]

end Sharp
