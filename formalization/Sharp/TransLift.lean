import Sharp.TransEval

/-! Scalar transfer under the actual row substitution. The clearing polynomial
and content are fixed before the exclusion polynomial is selected. -/
noncomputable section
namespace Sharp.Trans
open RoundTwo RoundTwo.Gen RoundTwoPlus Polynomial
open scoped nonZeroDivisors
variable {m : ℕ}

def push (e : K m ≃+* K m) (F : Polynomial (Params m)) : Polynomial (K m) :=
  (F.map (inc m)).map (e : K m →+* K m)

structure Cleared (e : K m ≃+* K m) (F U G : Polynomial (Params m))
    (b c : Params m) : Prop where
  original : RoundTwoPlus.Relation m F
  push_irred : Irreducible (push e F)
  push_degree : (push e F).natDegree = budget (m+3)
  push_lead : (push e F).leadingCoeff ≠ 0
  denom : b ≠ 0
  content : c ≠ 0
  clear : U.map (inc m) = C (inc m b) * push e F
  factor : U = C c * G
  compare : C U.leadingCoeff * G = C G.leadingCoeff * U
  primitive : G.IsPrimitive
  positive : 0 < G.natDegree
  degree : G.natDegree = budget (m+3)
  lead : G.leadingCoeff ≠ 0
  irreducible : Irreducible (G.map (inc m))
  assoc : Associated (G.map (inc m)) (push e F)
  evaluation : ∀ s : Param m ℚ, Regular s →
    U.map (MvPolynomial.eval s) = C (MvPolynomial.eval s b) * fiberPolynomial m F (row s)

theorem specialization_identity
    (e : K m ≃+* K m) (he : ∀ i, e (generic m i) = flat (row (generic m)) i)
    (h : Regular (generic m)) (F U : Polynomial (Params m)) (b : Params m)
    (hu : U.map (inc m) = C (inc m b) * push e F)
    (s : Param m ℚ) (hs : Regular s) :
    U.map (MvPolynomial.eval s) = C (MvPolynomial.eval s b) * fiberPolynomial m F (row s) := by
  ext j
  have hj := congrArg (fun p : Polynomial (K m) => p.coeff j) hu
  simp only [coeff_map,coeff_C_mul,push] at hj
  rw [coeff_map,coeff_C_mul,fiberPolynomial,eval_tuple,coeff_map]
  exact (at_poly e he h hs (F.coeff j)).clear _ _ hj

theorem lift
    (e : K m ≃+* K m) (he : ∀ i, e (generic m i) = flat (row (generic m)) i)
    (h : Regular (generic m)) (F : Polynomial (Params m)) (hF : RoundTwoPlus.Relation m F) :
    ∃ U G : Polynomial (Params m), ∃ b c : Params m, Cleared e F U G b c := by
  have hi : Irreducible (push e F) := by
    unfold push
    rw [← Polynomial.mapEquiv_apply, MulEquiv.irreducible_iff]
    exact hF.irreducible
  have hinj : Function.Injective (inc m) := IsFractionRing.injective _ _
  have hd : (push e F).natDegree = budget (m+3) := by
    unfold push
    rw [natDegree_map_eq_of_injective (f := (e : K m →+* K m)) e.injective,
      natDegree_map_eq_of_injective hinj,hF.degree]
  let _ : StrongNormalizationMonoid (Params m) := Classical.choice inferInstance
  let _ : NormalizedGCDMonoid (Params m) :=
    UniqueFactorizationMonoid.toNormalizedGCDMonoid (Params m)
  let U := IsLocalization.integerNormalization (Params m)⁰ (push e F)
  obtain ⟨b,hb,eq⟩ := IsLocalization.integerNormalization_spec (Params m)⁰ (push e F)
  have hb' : inc m b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hu : U.map (inc m) = C (inc m b) * push e F := by
    rw [← IsScalarTower.algebraMap_smul (K m) b (push e F), ← C_mul'] at eq
    exact eq
  have hc : U.content ≠ 0 := mt content_eq_zero_iff.mp
    (mt (IsLocalization.integerNormalization_eq_zero_iff le_rfl (push e F)).mp hi.ne_zero)
  have hc' := (map_ne_zero_iff (inc m) hinj).mpr hc
  have ha : Associated (U.primPart.map (inc m)) (push e F) := by
    have h1 : C (inc m U.content) * U.primPart.map (inc m) = C (inc m b) * push e F := by
      rw [← hu, ← map_C, ← Polynomial.map_mul, ← eq_C_content_mul_primPart]
    refine (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hc').map C)).trans ?_
    rw [h1]
    exact (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hb').map C)).symm
  have hg : U.primPart.natDegree = budget (m+3) := by
    rw [natDegree_primPart, ← natDegree_map_eq_of_injective hinj, hu, natDegree_C_mul hb', hd]
  have hcmp : C U.leadingCoeff * U.primPart = C U.primPart.leadingCoeff * U := by
    have hl : U.leadingCoeff = U.content * U.primPart.leadingCoeff := by
      calc
        U.leadingCoeff = (C U.content * U.primPart).leadingCoeff :=
          congrArg leadingCoeff U.eq_C_content_mul_primPart
        _ = U.content * U.primPart.leadingCoeff := by rw [leadingCoeff_mul,leadingCoeff_C]
    rw [hl,map_mul, mul_comm (C U.content), mul_assoc, ← eq_C_content_mul_primPart]
  exact ⟨U,U.primPart,b,U.content,hF,hi,hd,leadingCoeff_ne_zero.mpr hi.ne_zero,
    (map_ne_zero_iff (inc m) hinj).mp hb',hc,hu,U.eq_C_content_mul_primPart,hcmp,
    U.isPrimitive_primPart,by rw [hg]; exact Nat.succ_pos _,hg,
    leadingCoeff_ne_zero.mpr U.primPart_ne_zero,ha.symm.irreducible hi,ha,
    specialization_identity e he h F U b hu⟩

end Sharp.Trans
