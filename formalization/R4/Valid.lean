import RoundTwo.AffineChart
import RoundTwo.DBase
import RoundTwo.Loss
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free

/-! # The entire valid affine critical algebra

Each finite family in the localization admits homogeneous representatives
after multiplication by one common unit. Multiplying again by the square
of the facet product places the classes in the residual crossing kernel.
Only the rank of that kernel is used before proving finiteness.
-/

noncomputable section
namespace RoundFour
open RoundTwo MvPolynomial
open scoped BigOperators

variable {n : ℕ} (P : CData n)

abbrev criticalIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {Cyclic.F P.σ P.a P.apex 0, Cyclic.F P.σ P.a P.apex 1}

abbrev Critical := MvPolynomial (Fin 2) ℚ ⧸ criticalIdeal P

abbrev nd : Critical P :=
  Ideal.Quotient.mk (criticalIdeal P) (Cyclic.N P.σ P.a P.apex * Cyclic.D P.a)

abbrev Valid := Localization.Away (nd P)

/-- The Round Two algebra in its original indexing. -/
theorem valid_eq_gen {r : ℕ} (Q : CData (r+3)) : Valid Q = Gen.Valid Q.a := rfl

abbrev project : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] Valid P :=
  (IsScalarTower.toAlgHom ℚ (Critical P) (Valid P)).comp (Ideal.Quotient.mkₐ ℚ (criticalIdeal P))

def restrict : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Valid P :=
  (project P).comp (Cyclic.Zchart.toRatAlgHom)

theorem restrict_apply (x : MvPolynomial (Fin 3) ℚ) :
    restrict P x = project P (Cyclic.Zchart x) := rfl

theorem restrict_D_unit : IsUnit (restrict P P.D) := by
  have h : IsUnit (project P (Cyclic.N P.σ P.a P.apex * Cyclic.D P.a)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Valid P) (nd P)
  rw [map_mul] at h
  rw [restrict_apply, CData.D, Cyclic.Zchart_Dh]
  exact (IsUnit.mul_iff.mp h).2

theorem restrict_reduced {e : ℕ} {G : MvPolynomial (Fin 3) ℚ} (j : Fin 2)
    (h : P.F j.castSucc = X 2 ^ e * G) : restrict P G = 0 := by
  have hm : Cyclic.F P.σ P.a P.apex j ∈ criticalIdeal P :=
    Ideal.subset_span (by fin_cases j <;> simp)
  have hz : restrict P (P.F j.castSucc) = 0 := by
    rw [restrict_apply, CData.F, Cyclic.Zchart_Fh]
    change algebraMap (Critical P) (Valid P)
      (Ideal.Quotient.mk (criticalIdeal P) (Cyclic.F P.σ P.a P.apex j)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
  have hZ : restrict P (X 2) = 1 := by simp [restrict_apply, Cyclic.Zchart]
  rwa [h, map_mul, map_pow, hZ, one_pow, one_mul] at hz

/-- A common power of the specified product clears any finite family,
even in the presence of torsion in the quotient. -/
theorem common_numerators {ι : Type} [Finite ι] (x : ι → Valid P) :
    ∃ u : Valid P, IsUnit u ∧ ∀ j, ∃ p : MvPolynomial (Fin 2) ℚ, project P p = u * x j := by
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (nd P)) x
  refine ⟨algebraMap (Critical P) (Valid P) s.val, IsLocalization.map_units (S := Valid P) s, ?_⟩
  intro j
  obtain ⟨a, ha⟩ := hs j
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [Algebra.smul_def] at ha
  exact ⟨p, ha⟩

/-- One homogeneous degree works for all the numerators. The lower bound
can be chosen after obtaining their polynomial representatives. -/
theorem family_lifts {ι : Type} [Fintype ι] (x : ι → Valid P) (lo : ℕ) :
    ∃ (u : Valid P) (t : ℕ) (p : ι → MvPolynomial (Fin 3) ℚ),
      IsUnit u ∧ lo ≤ t ∧ ∀ j, (p j).IsHomogeneous t ∧ restrict P (p j) = u * x j := by
  obtain ⟨u, hu, hx⟩ := common_numerators P x
  choose q hq using hx
  choose d a ha he using fun j => Affine.lift_binary (q j)
  let t := max lo (Finset.univ.sup d)
  have ht (j : ι) : d j ≤ t :=
    (Finset.le_sup (f := d) (Finset.mem_univ j)).trans (le_max_right _ _)
  refine ⟨u, t, fun j => X 2 ^ (t - d j) * a j, hu, le_max_left _ _, ?_⟩
  intro j
  obtain ⟨hh, hz⟩ := Affine.pad (ha j) (ht j)
  exact ⟨hh, by rw [restrict_apply, hz, he j, hq j]⟩

/-- The residual estimate applies to arbitrary denominator-square multiples
in the stable degree range. No scalar-power degree threshold is needed. -/
theorem residual_relation {e k : ℕ} {G H : MvPolynomial (Fin 3) ℚ}
    (r : Reduced P e G H) (hk : 2 * (P.m-e) ≤ k) (hi : 2*n-2 ≤ k)
    (f : Fin (budget n+1) → Rank.S ℚ k) (hf : ∀ j, P.D^2 ∣ (f j).val) :
    ∃ c : Fin (budget n+1) → ℚ, (∃ j, c j ≠ 0) ∧ ∃ y z : Rank.S ℚ (k-(P.m-e)),
      (∑ j, c j • (f j).val) = G * y.val + H * z.val := by
  obtain ⟨g, h, _, _, bound⟩ := Loss.estimate P r
  have hm : ∀ j, (Rank.relations G H (P.m-e) k).mkQ (f j) ∈
      LinearMap.ker (Residual.descended (Loss.maps P e) (P.m-e) k g h) :=
    fun j => Residual.crossing_class_mem_ker (Loss.selection P e) (Loss.charts P e)
      (Loss.full P e) g h (P.m-e) (x := f j) (hf j)
  obtain ⟨c, hc, hmem⟩ := Residual.kernel_relation (Loss.maps P e) g h f hm
    (bound k hk hi).2.2.2
  obtain ⟨a, ⟨y, hy⟩, b, ⟨z, hz⟩, hab⟩ := Submodule.mem_sup.mp hmem
  refine ⟨c, hc, y, z, ?_⟩
  have he := congrArg (homogeneousSubmodule (Fin 3) ℚ k).subtype hab.symm
  rw [map_sum, map_add] at he
  simp only [map_smul] at he
  rw [hy, hz]
  exact he

theorem dependent (x : Fin (budget n+1) → Valid P) : ¬LinearIndependent ℚ x := by
  obtain ⟨e, G, H, r, _⟩ := Loss.R8c_LOSS P
  obtain ⟨u, t, p, hu, ht, hp⟩ := family_lifts P x (max (2*(P.m-e)) (2*n-2))
  have hD : P.D.IsHomogeneous n := by
    simpa only [Fintype.card_fin] using Cyclic.homogeneous_Dh P.a
  let f : Fin (budget n+1) → Rank.S ℚ (n*2+t) :=
    fun j => ⟨P.D^2 * p j, (hD.pow 2).mul (hp j).1⟩
  obtain ⟨c, hc, y, z, he⟩ := residual_relation P r (k := n*2+t)
    (by omega) (by omega) f (fun j => dvd_mul_right _ _)
  refine Fintype.not_linearIndependent_iff.mpr ⟨c, ?_, hc⟩
  have hz := congrArg (restrict P) he
  rw [map_sum, map_add, map_mul, map_mul, restrict_reduced P 0 r.left,
    restrict_reduced P 1 r.right, zero_mul, zero_mul, zero_add] at hz
  apply ((restrict_D_unit P).pow 2 |>.mul hu).mul_left_cancel
  rw [mul_zero, Finset.mul_sum, ← hz]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = restrict P (c j • (P.D^2 * p j))
  rw [map_smul, map_mul, map_pow, (hp j).2, mul_smul_comm, mul_assoc]

/-- The cardinal rank argument explicitly excludes infinite dimension. -/
theorem finite_of_dependence {V : Type} [AddCommGroup V] [Module ℚ V] {b : ℕ}
    (h : ∀ x : Fin (b+1) → V, ¬LinearIndependent ℚ x) :
    FiniteDimensional ℚ V ∧ Module.finrank ℚ V ≤ b := by
  have hr : Module.rank ℚ V < ((b+1 : ℕ) : Cardinal) := by
    by_contra! hle
    obtain ⟨x, hx⟩ := exists_linearIndependent_of_le_rank hle
    exact h x hx
  have hf : Module.Finite ℚ V := Module.rank_lt_aleph0_iff.mp
    (hr.trans Cardinal.natCast_lt_aleph0)
  refine ⟨hf, Nat.le_of_lt_succ ?_⟩
  rw [← Module.finrank_eq_rank ℚ V] at hr
  exact_mod_cast hr

theorem valid_bound : FiniteDimensional ℚ (Valid P) ∧
    Module.finrank ℚ (Valid P) ≤ budget n :=
  finite_of_dependence (dependent P)

theorem gen_bound {r : ℕ} (Q : CData (r+3)) :
    FiniteDimensional ℚ (Gen.Valid Q.a) ∧
    Module.finrank ℚ (Gen.Valid Q.a) ≤ budget (r+3) :=
  valid_bound Q

end RoundFour
