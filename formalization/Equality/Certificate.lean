import Equality.Presentation

/-! Finite certificates for a basis and the rational multiplication matrix. -/

noncomputable section
namespace RoundFour
open RoundTwo MvPolynomial Module

variable {n l : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]

/-- A finite polynomial identity with an arbitrary saturation exponent. -/
def SaturatedEq (P : CData n) (p q : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∃ (k : ℕ) (a b : MvPolynomial (Fin 2) ℚ),
    (Cyclic.N P.σ P.a P.apex * Cyclic.D P.a)^k * (p-q) =
      a * Cyclic.F P.σ P.a P.apex 0 + b * Cyclic.F P.σ P.a P.apex 1

/-- Rational coordinates in a proposed finite model, transferred to the
candidate polynomial representatives. -/
def table (B : Basis (Fin l) ℚ R) (p : Fin l → MvPolynomial (Fin 2) ℚ) (x : R) :=
  ∑ i, B.repr x i • p i

/-- The model is specified by a rational multiplication table in basis B.
The map φ is specified by the two images of the polynomial variables. -/
structure Certificate (P : CData n) (φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] R)
    (B : Basis (Fin l) ℚ R) (p : Fin l → MvPolynomial (Fin 2) ℚ) (r : R) : Prop where
  zeros : ∀ j, φ (Cyclic.F P.σ P.a P.apex j) = 0
  unit : IsUnit (φ (Cyclic.N P.σ P.a P.apex * Cyclic.D P.a))
  scalar : r * φ (Cyclic.D P.a) = φ (Cyclic.N P.σ P.a P.apex)
  images : ∀ i, φ (p i) = B i
  one : SaturatedEq P 1 (table B p 1)
  mul : ∀ j i, SaturatedEq P (X j * p i) (table B p (φ (X j) * B i))

variable {P : CData n} {φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] R}
  {B : Basis (Fin l) ℚ R} {p : Fin l → MvPolynomial (Fin 2) ℚ} {r : R}

theorem Certificate.reverse (c : Certificate P φ B p r) :
    ∃ e : Valid P →ₐ[ℚ] R, (∀ q, e (project P q) = φ q) ∧ e (value P) = r := by
  have hk : criticalIdeal P ≤ RingHom.ker φ.toRingHom := by
    apply Ideal.span_le.mpr
    intro q hq
    rcases Set.mem_insert_iff.mp hq with h | h
    · rw [h]; exact c.zeros 0
    · rw [Set.mem_singleton_iff.mp h]; exact c.zeros 1
  let g : Critical P →+* R :=
    Ideal.Quotient.lift (criticalIdeal P) φ.toRingHom (fun _ h => hk h)
  have hu : IsUnit (g (nd P)) := c.unit
  let e := (IsLocalization.Away.lift (nd P) (S := Valid P) hu).toRatAlgHom
  have he (q) : e (project P q) = φ q :=
    IsLocalization.Away.lift_eq (S := Valid P) (nd P) hu (Ideal.Quotient.mk (criticalIdeal P) q)
  refine ⟨e, he, ?_⟩
  have h := c.unit
  rw [map_mul] at h
  apply (IsUnit.mul_iff.mp h).2.mul_right_cancel
  rw [c.scalar, ← he, ← he, ← map_mul, value_mul_D]

theorem Certificate.spans (c : Certificate P φ B p r) :
    ⊤ ≤ Submodule.span ℚ (Set.range (fun i => project P (p i))) := by
  let S := Submodule.span ℚ (Set.range (fun i => project P (p i)))
  have ht (x : R) : project P (table B p x) ∈ S := by
    simp only [table, map_sum, map_smul]
    exact S.sum_mem fun i _ => S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have ho : (1 : Valid P) ∈ S := by
    have he := (project_eq_iff P _ _).mpr c.one
    rw [map_one] at he
    rw [he]
    exact ht _
  have hx (j : Fin 2) (x : Valid P) (h : x ∈ S) : project P (X j) * x ∈ S := by
    induction h using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i, rfl⟩ := h
      rw [← map_mul, (project_eq_iff P _ _).mpr (c.mul j i)]
      exact ht _
    | zero => rw [mul_zero]; exact S.zero_mem
    | add x y _ _ a b => rw [mul_add]; exact S.add_mem a b
    | smul a x _ ih => rw [mul_smul_comm]; exact S.smul_mem _ ih
  intro x hx_top
  clear hx_top
  obtain ⟨q, rfl⟩ := project_surjective P x
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [C_eq_algebraMap, AlgHom.commutes]
    simpa only [Algebra.smul_def, mul_one] using S.smul_mem a ho
  | add a b hi hj => rw [map_add]; exact S.add_mem hi hj
  | mul_X a j hi => rw [map_mul, mul_comm]; exact hx _ _ hi

/-- The reverse model certifies independence while polynomial identities
certify spanning. Together they determine the multiplication polynomial. -/
theorem Certificate.sound (c : Certificate P φ B p r) :
    (∃ W : Basis (Fin l) ℚ (Valid P), ∀ i, W i = project P (p i)) ∧
      inputPolynomial P = Matrix.charpoly (fun i j => B.repr (r * B j) i) := by
  obtain ⟨e, he, hv⟩ := c.reverse
  have hli : LinearIndependent ℚ (fun i => project P (p i)) := by
    apply LinearIndependent.of_comp e.toLinearMap
    have h : e.toLinearMap ∘ (fun i => project P (p i)) = B := by
      funext i
      exact (he _).trans (c.images i)
    rw [h]
    exact B.linearIndependent
  let W := Basis.mk hli c.spans
  have hw (i) : W i = project P (p i) := Basis.mk_apply _ _ _
  have hw' (i) : e (W i) = B i := by rw [hw, he, c.images]
  have hm : W.repr.toLinearMap = B.repr.toLinearMap.comp e.toLinearMap := by
    apply W.ext
    intro i
    change W.repr (W i) = B.repr (e (W i))
    rw [hw', Basis.repr_self, Basis.repr_self]
  have hc (x : Valid P) : W.repr x = B.repr (e x) := DFunLike.congr_fun hm x
  refine ⟨⟨W, hw⟩, ?_⟩
  let := (valid_bound P).1
  change valuePoly (value P) = _
  rw [value_matrix (value P) W]
  congr 1
  ext i j
  rw [hc, map_mul, hw', hv]

theorem certificate_exists (P : CData n) :
    ∃ l ≤ budget n, ∃ (B : Basis (Fin l) ℚ (Valid P)) (p : Fin l → MvPolynomial (Fin 2) ℚ),
      Certificate P (project P) B p (value P) := by
  obtain ⟨B, p, hp, _⟩ := input_basis P
  have ht (x : Valid P) : project P (table B p x) = x := by
    simp only [table, map_sum, map_smul, hp, Basis.sum_repr]
  refine ⟨_, (valid_bound P).2, B, p, ?_, ?_, value_mul_D P, hp, ?_, ?_⟩
  · intro j
    have h : Cyclic.F P.σ P.a P.apex j ∈ criticalIdeal P :=
      Ideal.subset_span (by fin_cases j <;> simp)
    change algebraMap (Critical P) (Valid P)
      (Ideal.Quotient.mk (criticalIdeal P) (Cyclic.F P.σ P.a P.apex j)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]
  · exact IsLocalization.Away.algebraMap_isUnit (S := Valid P) (nd P)
  · apply (project_eq_iff P _ _).mp
    rw [map_one, ht]
  · intro j i
    apply (project_eq_iff P _ _).mp
    rw [map_mul, hp, ht]

/-- Certificates exist within the budget. Every successful certificate
recovers both a basis of the full algebra and its critical-value polynomial. -/
theorem certificate_recovery (P : CData n) :
    (∃ l ≤ budget n, ∃ (B : Basis (Fin l) ℚ (Valid P)) (p : Fin l → MvPolynomial (Fin 2) ℚ),
      Certificate P (project P) B p (value P)) ∧
    ∀ {l : ℕ} {R : Type} [CommRing R] [Algebra ℚ R] (φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] R)
      (B : Basis (Fin l) ℚ R) (p : Fin l → MvPolynomial (Fin 2) ℚ) (r : R),
      Certificate P φ B p r →
        (∃ W : Basis (Fin l) ℚ (Valid P), ∀ i, W i = project P (p i)) ∧
        inputPolynomial P = Matrix.charpoly (fun i j => B.repr (r * B j) i) :=
  ⟨certificate_exists P, fun _ _ _ _ c => c.sound⟩

end RoundFour
