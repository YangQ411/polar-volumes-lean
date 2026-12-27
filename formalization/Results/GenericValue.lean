import Results.IncidenceFiber

open PolarVolumes.Fields MvPolynomial IntermediateField
namespace PolarVolumes.Incidence
noncomputable section
variable {ι : Type} [Fintype ι] (σ : Equiv.Perm ι)

section
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E] [Algebra K E]
  [Algebra (Coord σ ℚ) E] [IsFractionRing (Coord σ ℚ) E]

/-- The chart coordinates generate the fraction field of the localized ring. -/
theorem chartGenerators (B : IntermediateField K E)
    (h : ∀ j : ι × Bool,
      algebraMap (Coord σ ℚ) E (algebraMap (Poly ℚ ι) (Coord σ ℚ) (X j)) ∈ B) :
    B = ⊤ := by
  let R := Poly ℚ ι
  let T := Coord σ ℚ
  let g := algebraMap T E
  have hp (p : R) : g (algebraMap R T p) ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C q =>
      change g (algebraMap R T (algebraMap ℚ R q)) ∈ B
      rw [← IsScalarTower.algebraMap_apply ℚ R T]
      change algebraMap T E (algebraMap ℚ T q) ∈ B
      rw [← IsScalarTower.algebraMap_apply ℚ T E, IsScalarTower.algebraMap_apply ℚ K E]
      exact B.algebraMap_mem _
    | add p q hp hq =>
      rw [map_add,map_add]
      exact B.add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul,map_mul]
      exact B.mul_mem hp (h j)
  have ht (z : T) : g z ∈ B := by
    obtain ⟨⟨p,s⟩,he⟩ := IsLocalization.surj (Submonoid.powers (polynomial σ ℚ)) z
    have hn := ((IsLocalization.map_units T s).map g).ne_zero
    have eq : g z = g (algebraMap R T p) / g (algebraMap R T s) := by
      rw [eq_div_iff hn, ← map_mul]
      exact congrArg g he
    rw [eq]
    exact B.div_mem (hp _) (hp _)
  apply top_unique
  intro w _
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective T w
  exact B.div_mem (ht x) (ht y)

variable [Algebra (Poly ℚ ι) K] [IsFractionRing (Poly ℚ ι) K]

theorem fieldGeneration [FiniteDimensional K E]
    (h : ∀ p : Poly ℚ ι, algebraMap K E (algebraMap (Poly ℚ ι) K p) =
      algebraMap (Coord σ ℚ) E (projection σ p)) :
    let g := IsScalarTower.toAlgHom ℚ (Coord σ ℚ) E
    let x := mapPair g (genericPt σ).val.2
    let a := mapPair g ∘ (genericPt σ).val.1
    let f := twiceArea σ (chart a x) / 2
    critical σ a x ∧ f ≠ 0 ∧ adjoin K ({x.1,x.2} : Set E) = K⟮f⟯ ∧ K⟮f⟯ = ⊤ := by
  intro g x a f
  have ha : (fun i : ι => (algebraMap K E (param K false i),algebraMap K E (param K true i))) = a := by
    funext i
    simp only [param,h,projection,tupleEval,aeval_X]
    rfl
  have hc : critical σ a x := map_critical σ g _ _ (genericPt σ).property
  have hf : f ≠ 0 :=
    div_ne_zero (right_ne_zero_of_mul hc.2.1.ne_zero) (by norm_num)
  have he := fieldFromStationarity σ K E x
  rw [ha] at he
  have hd := (stationaryIff σ a x hc.1).mpr hc.2.2
  have heq := he (fun i => (hc.1 i).ne_zero) hd.1 hd.2 hf
  refine ⟨hc,hf,heq,?_⟩
  rw [← heq]
  let B := adjoin K ({x.1,x.2} : Set E)
  have hx : x.1 ∈ B := subset_adjoin K _ (by simp)
  have hy : x.2 ∈ B := subset_adjoin K _ (by simp)
  have hq (i : ι) : (chart a x i).1 ∈ B ∧ (chart a x i).2 ∈ B := by
    rw [← ha]
    have hu := B.algebraMap_mem (param K false i)
    have hv := B.algebraMap_mem (param K true i)
    have hs := B.sub_mem B.one_mem (B.add_mem (B.mul_mem hu hx) (B.mul_mem hv hy))
    simp only [chart,scale,paired,Ring.inverse_eq_inv]
    exact ⟨B.mul_mem (B.inv_mem hs) hu, B.mul_mem (B.inv_mem hs) hv⟩
  have hr : shift (chart a x) x = pairOf σ g := by
    have hn := natural σ g _ _ (genericPt σ).property
    have hi : (criticalPoints σ ℚ (Coord σ ℚ)).symm (genericPt σ) = AlgHom.id ℚ _ :=
      (criticalPoints σ ℚ (Coord σ ℚ)).symm_apply_apply _
    change (criticalPoints σ ℚ E).symm ⟨(a,x),hc⟩ =
      g.comp ((criticalPoints σ ℚ (Coord σ ℚ)).symm (genericPt σ)) at hn
    rw [hi,AlgHom.comp_id] at hn
    apply_fun represent σ ℚ E at hn
    unfold criticalPoints at hn
    rw [Equiv.symm_trans_apply,Equiv.apply_symm_apply] at hn
    exact congrArg Subtype.val hn
  apply chartGenerators σ
  rintro ⟨i,b⟩
  have hr' : (pairOf σ g i).1 ∈ B ∧ (pairOf σ g i).2 ∈ B := by
    rw [← hr]
    exact ⟨B.add_mem (hq i).1 hx,B.add_mem (hq i).2 hy⟩
  cases b
  · exact hr'.1
  · exact hr'.2
end

theorem separateByValue {K E Ω : Type} [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra K Ω] (f : E) (ht : K⟮f⟯ = ⊤)
    (φ ψ : E →ₐ[K] Ω) (h : φ f = ψ f) : φ = ψ := by
  have he : φ.comp K⟮f⟯.val = ψ.comp K⟮f⟯.val := by
    apply adjoin_algHom_ext K
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact h
  ext z
  exact DFunLike.congr_fun he ⟨z,ht.ge mem_top⟩

/-- The actual generic point over the fraction field of the incidence ring.
The embedding of the parameter field is fixed on every parameter polynomial
by the projection. The value generates the entire function field, hence
distinguishes every pair of different embeddings over the parameter field. -/
theorem genericValueField (n : ℕ) :
    let σ := finRotate (n+3)
    let R := Poly ℚ (Fin (n+3))
    let T := Coord σ ℚ
    let _ : IsDomain T := (incidenceIrreducibility n ℚ).1
    let K := FractionRing R
    let E := FractionRing T
    let g := IsScalarTower.toAlgHom ℚ T E
    let x := mapPair g (genericPt σ).val.2
    let a := mapPair g ∘ (genericPt σ).val.1
    let f := twiceArea σ (chart a x) / 2
    ∃ (_ : Algebra K E),
      (∀ r : R, algebraMap K E (algebraMap R K r) = algebraMap T E (projection σ r)) ∧
      FiniteDimensional K E ∧ Algebra.IsSeparable K E ∧ critical σ a x ∧ f ≠ 0 ∧
      adjoin K ({x.1,x.2} : Set E) = K⟮f⟯ ∧ K⟮f⟯ = ⊤ ∧
      (∀ (Ω : Type) [Field Ω] [Algebra K Ω] (φ ψ : E →ₐ[K] Ω), φ f = ψ f → φ = ψ) := by
  intro σ R T hT K E g x a f
  let _ : CharZero T := charZero_of_injective_algebraMap (algebraMap ℚ T).injective
  obtain ⟨alg,_,hproj,_,hfin,hsep,_⟩ := incidenceGenericFiniteness n
  obtain ⟨hc,hf,heq,ht⟩ := fieldGeneration σ (K := K) (E := E) hproj
  exact ⟨alg,hproj,hfin,hsep,hc,hf,heq,ht,fun _ _ _ => separateByValue f ht⟩

end
end PolarVolumes.Incidence
