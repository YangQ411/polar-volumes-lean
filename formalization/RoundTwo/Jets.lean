import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The crossing algebra

The inner dual variable is u and the outer one v. The second coefficient
of the outer dual number is itself a dual number, retaining the mixed term.
-/

noncomputable section
namespace RoundTwo.Jets
open MvPolynomial TrivSqZeroExt

abbrev Jet (K : Type*) := DualNumber (DualNumber K)

variable {K : Type*} [Field K]

def u : Jet K := inl DualNumber.eps
def v : Jet K := DualNumber.eps

@[simp] theorem u_sq : (u : Jet K) ^ 2 = 0 := by
  ext <;> simp [u, pow_two]

@[simp] theorem v_sq : (v : Jet K) ^ 2 = 0 := DualNumber.eps_pow_two

theorem uv_ne : (u * v : Jet K) ≠ 0 := by
  intro h
  have := congrArg (fun x : Jet K => x.snd.snd) h
  simp [u, v] at this

def residue : Jet K →ₐ[K] K :=
  (fstHom K K K).comp (fstHom K (DualNumber K) (DualNumber K))

@[simp] theorem residue_apply (x : Jet K) : residue x = x.fst.fst := rfl

theorem unit_iff (x : Jet K) : IsUnit x ↔ residue x ≠ 0 := by
  rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, residue_apply]

def coeffs : Jet K ≃ₗ[K] (Fin 4 → K) where
  toFun x := ![x.fst.fst, x.fst.snd, x.snd.fst, x.snd.snd]
  invFun c := ⟨⟨c 0, c 1⟩, ⟨c 2, c 3⟩⟩
  left_inv _ := rfl
  right_inv c := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' a x := by funext i; fin_cases i <;> rfl

theorem expansion (x : Jet K) :
    x.fst.fst • (1 : Jet K) + x.fst.snd • u + x.snd.fst • v + x.snd.snd • (u * v) = x := by
  ext <;> simp [u, v]

theorem coeffs_apply (x : Jet K) :
    coeffs x = ![x.fst.fst, x.fst.snd, x.snd.fst, x.snd.snd] := rfl

def basis : Module.Basis (Fin 4) K (Jet K) := Module.Basis.ofEquivFun coeffs

theorem basis_eq : (basis : Fin 4 → Jet K) = ![1, u, v, u * v] := by
  rw [basis, Module.Basis.coe_ofEquivFun]
  funext i
  apply coeffs.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  fin_cases i <;> fin_cases j <;> simp [coeffs_apply, u, v]

instance : Module.Finite K (Jet K) := Module.Finite.of_basis basis

theorem finrank (K : Type*) [Field K] : Module.finrank K (Jet K) = 4 := by
  rw [Module.finrank_eq_card_basis (basis : Module.Basis (Fin 4) K (Jet K)), Fintype.card_fin]

theorem hom_ext {A : Type*} [CommRing A] [Algebra K A] {f g : Jet K →ₐ[K] A}
    (hu : f u = g u) (hv : f v = g v) : f = g := by
  apply AlgHom.ext
  intro x
  rw [← expansion x]
  simp only [map_add, map_smul, map_one, map_mul, hu, hv]

section Lift

variable {A : Type*} [CommRing A] [Algebra K A]

def lift (a b : A) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) : Jet K →ₐ[K] A :=
  DualNumber.lift ⟨(DualNumber.lift ⟨(Algebra.ofId K A, a),
    by simpa [pow_two] using ha, fun _ => Commute.all _ _⟩, b),
    by simpa [pow_two] using hb, fun _ => Commute.all _ _⟩

@[simp] theorem lift_u (a b : A) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) :
    lift (K := K) a b ha hb u = a := by simp [u, lift]

@[simp] theorem lift_v (a b : A) (ha : a ^ 2 = 0) (hb : b ^ 2 = 0) :
    lift (K := K) a b ha hb v = b := by simp [v, lift]

end Lift

/-- The two polynomial relations, imposed together. -/
def squares (K : Type*) [Field K] : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {X 0 ^ 2, X 1 ^ 2}

def fromPoly : MvPolynomial (Fin 2) K →ₐ[K] Jet K := aeval (R := K) ![(u : Jet K), v]

theorem squares_le : squares K ≤ RingHom.ker (fromPoly (K := K)).toRingHom := by
  rw [squares, Ideal.span_le]
  rintro x (rfl | hx)
  · change fromPoly (X 0 ^ 2 : MvPolynomial (Fin 2) K) = 0
    simp [fromPoly]
  · rw [Set.mem_singleton_iff] at hx
    subst x
    change fromPoly (X 1 ^ 2 : MvPolynomial (Fin 2) K) = 0
    simp [fromPoly]

theorem coeffs_mul (x y : Jet K) :
    coeffs (x * y) = ![
      x.fst.fst * y.fst.fst,
      x.fst.fst * y.fst.snd + x.fst.snd * y.fst.fst,
      x.fst.fst * y.snd.fst + x.snd.fst * y.fst.fst,
      (x.fst.fst * y.snd.snd + x.fst.snd * y.snd.fst) +
        (x.snd.fst * y.fst.snd + x.snd.snd * y.fst.fst)] := rfl

def reduce : MvPolynomial (Fin 2) K ⧸ squares K →ₐ[K] Jet K :=
  Ideal.Quotient.liftₐ _ fromPoly (fun _ hx => squares_le hx)

theorem reduce_mk (p : MvPolynomial (Fin 2) K) :
    reduce (Ideal.Quotient.mkₐ K (squares K) p) = fromPoly p := rfl

theorem mk_sq (i : Fin 2) :
    Ideal.Quotient.mkₐ K (squares K) (X i) ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, squares]
  apply Ideal.subset_span
  fin_cases i <;> simp

/-- Exact algebra identification with the quotient, including multiplication. -/
def quotientEquiv : (MvPolynomial (Fin 2) K ⧸ squares K) ≃ₐ[K] Jet K := by
  let g := lift (K := K) _ _ (mk_sq (K := K) 0) (mk_sq (K := K) 1)
  apply AlgEquiv.ofAlgHom reduce g
  · refine hom_ext (K := K) (A := Jet K) ?_ ?_ <;>
      simp [g, reduce_mk, fromPoly, -Ideal.Quotient.mkₐ_eq_mk]
  · have h : (g.comp reduce).comp (Ideal.Quotient.mkₐ K (squares K)) =
        Ideal.Quotient.mkₐ K (squares K) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [g, reduce_mk, fromPoly, -Ideal.Quotient.mkₐ_eq_mk]
    apply AlgHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective K (squares K) x
    exact DFunLike.congr_fun h p

theorem quotientEquiv_mk (p : MvPolynomial (Fin 2) K) :
    quotientEquiv (Ideal.Quotient.mkₐ K (squares K) p) = aeval (R := K) ![(u : Jet K), v] p := rfl

end RoundTwo.Jets
