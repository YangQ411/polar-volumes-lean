import Mathlib.RingTheory.Smooth.Locus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring

noncomputable section
namespace PolarVolumes.Toric
open Polynomial
open scoped DualNumber

/-- The third-order term of a lift is fixed by its linear part. -/
theorem cube_rigid {R : Type} [CommRing R] (t z : R) (h4 : t^4 = 0)
    (h : z - t ∈ Ideal.span ({t^2} : Set R)) : z^3 = t^3 := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp h
  rw [show z = t^2*a + t from (sub_eq_iff_eq_add.mp ha)]
  calc
    _ = t^3 + t^4 * (t^2*a^3 + 3*t*a^2 + 3*a) := by ring
    _ = t^3 := by rw [h4,zero_mul,add_zero]

/-- The tangent vector forces a contradiction to lifting through the
square-zero ideal (t²) of the fourth-order thickening. -/
theorem cubic_no_lift {B : Type} [CommRing B] [Algebra ℂ B]
    (F : B →ₐ[ℂ] DualNumber ℂ) (m p q : B)
    (hm : F m = ε) (hp : F p = 0) (hq : F q = 0) (hr : m^3 = p*q) :
    ¬ Algebra.FormallySmooth ℂ B := by
  intro hs
  let J := Ideal.span ({(X : ℂ[X])^4} : Set ℂ[X])
  let R := ℂ[X] ⧸ J
  let t : R := Ideal.Quotient.mk J X
  have h4 : t^4 = 0 := by
    unfold t
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have h3 : t^3 ≠ 0 := by
    unfold t
    rw [← map_pow,Ne,Ideal.Quotient.eq_zero_iff_mem]
    intro h
    have hd : (X : ℂ[X])^4 ∣ X^3 := Ideal.mem_span_singleton.mp h
    have hn := Polynomial.natDegree_le_of_dvd hd (pow_ne_zero _ X_ne_zero)
    simp at hn
  let I := Ideal.span ({t^2} : Set R)
  have hi : I^2 = ⊥ := by
    unfold I
    rw [Ideal.span_singleton_pow, ← pow_mul,Ideal.span_singleton_eq_bot]
    exact h4
  have hnil : IsNilpotent I := ⟨2,hi⟩
  let u := Ideal.Quotient.mk I t
  have hu : u*u = 0 := by
    unfold u
    rw [← map_mul,← pow_two,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let j : DualNumber ℂ →ₐ[ℂ] R ⧸ I := DualNumber.lift
    ⟨(Algebra.ofId ℂ (R ⧸ I),u),hu,fun x => mul_comm u (algebraMap ℂ (R ⧸ I) x)⟩
  have he : j ε = u := DualNumber.lift_apply_eps _
  let G := Algebra.FormallySmooth.lift I hnil (j.comp F)
  have red (x : B) : Ideal.Quotient.mk I (G x) = j (F x) :=
    Algebra.FormallySmooth.mk_lift I hnil (j.comp F) x
  have mem (x : B) (hx : F x = 0) : G x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,red,hx,map_zero]
  have hv : G p * G q = 0 := by
    have hm' := Ideal.mul_mem_mul (mem p hp) (mem q hq)
    have hsquare : I * I = ⊥ := (pow_two I).symm.trans hi
    rwa [hsquare,Ideal.mem_bot] at hm'
  have heq : G m - t ∈ I := by
    apply Ideal.Quotient.eq.mp
    rw [red,hm,he]
  apply h3
  rw [← cube_rigid t (G m) h4 heq,← map_pow,hr,map_mul,hv]

/-- Local smoothness would lift the tangent after inverting all functions
with nonzero value at the point. -/
theorem cubic_obstruction {B : Type} [CommRing B] [Algebra ℂ B]
    (I : Ideal B) [I.IsPrime] (F : B →ₐ[ℂ] DualNumber ℂ)
    (hI : ∀ z ∉ I, (F z).fst ≠ 0) (m p q : B)
    (hm : F m = ε) (hp : F p = 0) (hq : F q = 0) (hr : m^3 = p*q) :
    ¬ Algebra.IsSmoothAt ℂ I := by
  let S := Localization.AtPrime I
  let j := algebraMap B S
  have hu (s : I.primeCompl) : IsUnit (F s) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (hI _ s.property))
  let G : S →ₐ[ℂ] DualNumber ℂ := IsLocalization.liftAlgHom (f := F) hu
  have he (x : B) : G (j x) = F x := by
    unfold G j
    rw [IsLocalization.liftAlgHom_apply,IsLocalization.lift_eq]
    rfl
  exact cubic_no_lift G (j m) (j p) (j q) ((he m).trans hm) ((he p).trans hp)
    ((he q).trans hq) (by rw [← map_pow,hr,map_mul])
end PolarVolumes.Toric
end
