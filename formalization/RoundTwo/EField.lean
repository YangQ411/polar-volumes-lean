import RoundTwo.EFieldConjugates
import RoundTwo.EFieldPoints
import RoundTwo.BoundScalar

/-! # The generic field and all geometric values of the full valid localization -/

noncomputable section
namespace RoundTwo.EField
open Gen PolarVolumes.Incidence PolarVolumes.Fields PolarVolumes.GenericFiber IntermediateField
open scoped TensorProduct RoundTwo.DIncidence

/-- The actual regular value on the full critical algebra, evaluated on
the residue classes of both coordinates. -/
def observed (n : ℕ) : Valid (rows n) :=
  let _ : Algebra ℚ (Valid (rows n)) :=
    ((algebraMap (K n) (Valid (rows n))).comp (algebraMap ℚ (K n))).toAlgebra
  Clearing.value (σ n) (Cyclic.specialize (rows n) (algebraMap (K n) (Valid (rows n)))) 0
    (ValidPoints.coord (rows n) 0,ValidPoints.coord (rows n) 1)

set_option maxHeartbeats 1500000 in
structure Facts (n : ℕ) (E : Type) [Field E] [CharZero E]
    [Algebra (Coord (σ n) ℚ) E] [Algebra (K n) E]
    (a : Index n → E × E) (x : E × E) (f : E) : Prop where
  projected : ∀ r : Params n, algebraMap (K n) E (algebraMap (Params n) (K n) r) =
    algebraMap (Coord (σ n) ℚ) E (projection (σ n) r)
  normalized : Cyclic.specialize (rows n) (algebraMap (K n) E) = a
  fullFinite : Module.Finite (K n) (Valid (rows n))
  fullRank : Module.finrank (K n) (Valid (rows n)) = budget (n+3)
  transport :
    let _ : Algebra (Params n) (Coord (σ n) ℚ) := (projection (σ n)).toRingHom.toAlgebra
    ∃ (u : Valid (rows n) ≃ₐ[K n] (K n ⊗[Params n] Coord (σ n) ℚ))
      (v : (K n ⊗[Params n] Coord (σ n) ℚ) ≃ₐ[K n] E),
      (∀ r t, v (r ⊗ₜ[Params n] t) = algebraMap (K n) E r * algebraMap (Coord (σ n) ℚ) E t) ∧
      (v (u (ValidPoints.coord (rows n) 0)),v (u (ValidPoints.coord (rows n) 1))) = x ∧
      v (u (observed n)) = f
  finite : FiniteDimensional (K n) E
  separable : Algebra.IsSeparable (K n) E
  stationary : critical (σ n) a x
  localized : Clearing.localized (σ n) a 0 x
  regular : algebraMap (Coord (σ n) ℚ) E (regularValue (σ n)) = f
  actual : Clearing.value (σ n) a 0 x = f
  quotient : Clearing.atPair x (N a) / Clearing.atPair x (D a) = f
  nonzero : f ≠ 0
  coordinates : adjoin (K n) ({x.1,x.2} : Set E) = (K n)⟮f⟯
  primitive : (K n)⟮f⟯ = ⊤
  algebraic : IsAlgebraic (K n) f
  valueFinite : FiniteDimensional (K n) (K n)⟮f⟯
  fieldDegree : Module.finrank (K n) E = budget (n+3)
  valueDegree : Module.finrank (K n) (K n)⟮f⟯ = budget (n+3)
  minpolyDegree : (minpoly (K n) f).natDegree = budget (n+3)
  embeddings : Nat.card (E →ₐ[K n] Ω n) = budget (n+3)
  separates : Function.Injective (fun φ : E →ₐ[K n] Ω n => φ f)
  image : Set.range (fun φ : E →ₐ[K n] Ω n => φ f) = (minpoly (K n) f).rootSet (Ω n)
  rootCount : Nat.card ((minpoly (K n) f).rootSet (Ω n)) = budget (n+3)
  pointEquiv : ∃ e : (E →ₐ[K n] Ω n) ≃ Point n, ∀ φ,
    (e φ).val = (φ x.1, φ x.2) ∧ value n (e φ) = φ f
  distinct : Function.Injective (value n)
  pointImage : Set.range (value n) = (minpoly (K n) f).rootSet (Ω n)
  valueCount : Nat.card (Set.range (value n)) = budget (n+3)
  formula : (budget (n+3) : ℤ) = 2*((n:ℤ)+3)^2 - 11*((n:ℤ)+3) + 16

/-- Fix both fraction fields, the chart, the generic coordinates and the
signed area before choosing the projected field embedding. -/
def Conclusion (n : ℕ) : Prop :=
  let T := Coord (σ n) ℚ
  let _ : IsDomain T := (incidenceIrreducibility n ℚ).1
  let _ : CharZero T := charZero_of_injective_algebraMap (algebraMap ℚ T).injective
  let E := FractionRing T
  let g := IsScalarTower.toAlgHom ℚ T E
  let x := mapPair g (genericPt (σ n)).val.2
  let a := mapPair g ∘ (genericPt (σ n)).val.1
  let f := twiceArea (σ n) (chart a x) / 2
  ∃ (_ : Algebra (K n) E), Facts n E a x f

set_option maxHeartbeats 5000000 in
theorem generic (n : ℕ) : Conclusion n := by
  unfold Conclusion
  intro T hT h0 E g x a f
  let _ : Algebra (Params n) T := (projection (σ n)).toRingHom.toAlgebra
  obtain ⟨alg,tower,hproj,bij,hfin,hsep,_⟩ := incidenceGenericFiniteness n
  obtain ⟨hfull,hd,⟨u⟩⟩ := Lengths.R6b_VALID n
  let v := AlgEquiv.ofBijective _ bij
  have he : Module.finrank (K n) E = budget (n+3) :=
    (u.trans v).toLinearEquiv.finrank_eq.symm.trans hd
  obtain ⟨hc,hf,heq,ht⟩ := fieldGeneration (σ n) (K := K n) (E := E) hproj
  change ∀ r : Params n, algebraMap (K n) E (algebraMap (Params n) (K n) r) =
    algebraMap (Coord (σ n) ℚ) E (projection (σ n) r) at hproj
  have ha : Cyclic.specialize (rows n) (algebraMap (K n) E) = a := by
    funext i
    simp only [rows,Cyclic.specialize,variablePair,hproj,projection,tupleEval,MvPolynomial.aeval_X]
    rfl
  have hl := (Clearing.localized_iff (σ n) a 0 x (Cyclic.rotate_ne n)).mpr hc
  have hv : Clearing.value (σ n) a 0 x = f := Clearing.value_field (σ n) 0 a x (Cyclic.rotate_ne n) hc
  have hr : algebraMap T E (regularValue (σ n)) = f := by
    change g (regularValue (σ n)) = f
    rw [Clearing.regular_value (σ n) 0 (Cyclic.rotate_ne n),
      Clearing.value_natural (σ n) _ 0 _ g (Cyclic.rotate_ne n)
        (Clearing.localized_generic (σ n) 0 (Cyclic.rotate_ne n))]
    exact hv
  obtain ⟨hval,hmin,hemb,hinj,himg⟩ := conjugates (K n) E (Ω n) f ht
  have hcard := hemb.trans he
  obtain ⟨hpt,hdis,hrng⟩ := points n a x f ha hl hv hinj hcard
  have hroot : Nat.card ((minpoly (K n) f).rootSet (Ω n)) = budget (n+3) := by
    rw [← himg, ← Nat.card_congr (Equiv.ofInjective _ hinj)]
    exact hcard
  refine ⟨alg,hproj,ha,hfull,hd,?_,hfin,hsep,hc,hl,hr,hv,?_,hf,heq,ht,
    Algebra.IsAlgebraic.isAlgebraic _,inferInstance,he,hval.trans he,hmin.trans he,
    hcard,hinj,himg,hroot,hpt,hdis,hrng.trans himg,?_,?_⟩
  · let _ : Algebra ℚ (Valid (rows n)) :=
      ((algebraMap (K n) (Valid (rows n))).comp (algebraMap ℚ (K n))).toAlgebra
    obtain ⟨w,hw,hobs⟩ := DIncidence.compatible (rows n) (Lengths.parameter n) rfl
    have vt (t : T) : v (1 ⊗ₜ[Params n] t) = algebraMap T E t :=
      comparison_t (K n) E (Params n) T t
    refine ⟨w,v,comparison_tmul (K n) E (Params n) T,?_,?_⟩
    · rw [(Prod.mk.inj hw).1,(Prod.mk.inj hw).2,vt,vt]
      rfl
    · change w (observed n) = _ at hobs
      rw [hobs,vt,hr]
  · rw [div_eq_mul_inv,mul_comm]
    simpa only [Clearing.value,Ring.inverse_eq_inv] using hv
  · rw [hrng,himg,hroot]
  · simpa using Bound.budget_eq (n := n+3) (by omega)

end RoundTwo.EField
