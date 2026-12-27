import Wach.LengthNode
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.FinCases
noncomputable section
namespace Wach.Length
open MvPolynomial IsLocalization
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

theorem Regular.localize [IsDomain R] (S : Type*) [CommRing S] [Algebra R S]
    (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime S P] {x y : R}
    (r : Regular x y) : Regular (algebraMap R S x) (algebraMap R S y) := by
  intro p q e
  obtain ⟨⟨a,b⟩,ha⟩ := IsLocalization.surj P.primeCompl p
  obtain ⟨⟨c,d⟩,hc⟩ := IsLocalization.surj P.primeCompl q
  dsimp only at ha hc
  let l := algebraMap R S
  have eh : x*(a*d) = y*(c*b) := by
    apply IsLocalization.injective S P.primeCompl_le_nonZeroDivisors
    simp only [map_mul, ← ha, ← hc]
    linear_combination (algebraMap R S b.val * algebraMap R S d.val) * e
  obtain ⟨s,hs,ht⟩ := r _ _ eh
  refine ⟨mk' S s (b*d), ?_, ?_⟩
  · apply (map_units S (b*d)).mul_right_cancel
    rw [mul_assoc, mk'_spec, ← map_mul, ← hs, map_mul, ← ha]
    simp [map_mul,mul_assoc]
  · apply (map_units S (b*d)).mul_right_cancel
    rw [mul_assoc, mk'_spec, ← map_mul, ← ht, map_mul, ← hc]
    simp [map_mul,mul_comm,mul_left_comm]

variable (K : Type*) [Field K]
abbrev Plane := MvPolynomial (Fin 2) K
abbrev atZero : Plane K →ₐ[K] K := aeval (0 : Fin 2 → K)
abbrev point := RingHom.ker (atZero K)
instance pointPrime : (point K).IsPrime := RingHom.ker_isPrime (atZero K)
abbrev Germ := Localization.AtPrime (point K)
abbrev germ := algebraMap (Plane K) (Germ K)

theorem invert (y : (point K).primeCompl) : IsUnit (atZero K y.val) :=
  isUnit_iff_ne_zero.mpr y.property

def residue : Germ K →ₐ[K] K := liftAlgHom (invert K)
theorem res_germ (t : Plane K) : residue K (germ K t) = atZero K t :=
  lift_eq (S := Germ K) (g := (atZero K).toRingHom) (invert K) t

theorem polynomialRegular : Regular (X 0 : Plane K) (X 1) := by
  intro p q h
  have hd : (X 0 : Plane K) ∣ X 1*q := ⟨p,h.symm⟩
  obtain ⟨s,rfl⟩ := (prime_X.dvd_or_dvd hd).resolve_left
    (fun e => (by decide : (0 : Fin 2) ≠ 1) (X_dvd_X.mp e))
  exact ⟨s,mul_left_cancel₀ (prime_X (i := (0 : Fin 2))).ne_zero (by linear_combination h),rfl⟩

theorem polynomialPair (t : Plane K) :
    t-C (atZero K t) ∈ Ideal.span ({X 0,X 1} : Set (Plane K)) := by
  induction t using MvPolynomial.induction_on with
  | C x => simp [atZero]
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i _ =>
    simp only [map_mul, atZero, aeval_X, Pi.zero_apply, mul_zero,map_zero,sub_zero]
    apply Ideal.mul_mem_left
    apply Ideal.subset_span
    fin_cases i <;> simp

theorem origin : Origin (residue K) (germ K (X 0)) (germ K (X 1)) := by
  refine ⟨?_, ?_, (polynomialRegular K).localize (Germ K) (point K)⟩
  · intro r hr
    obtain ⟨x,y,rfl⟩ := exists_mk'_eq (point K).primeCompl r
    apply (IsLocalization.AtPrime.isUnit_mk'_iff (Germ K) (point K) x y).mpr
    change atZero K x ≠ 0
    rw [← res_germ]
    change residue K (algebraMap _ _ x) ≠ 0
    rw [← mk'_spec (Germ K) x y,map_mul]
    exact mul_ne_zero hr ((map_units (Germ K) y).map (residue K)).ne_zero
  · apply le_antisymm
    · intro t ht
      obtain ⟨⟨x,y⟩,e⟩ := IsLocalization.surj (point K).primeCompl t
      change t*germ K y.val = germ K x at e
      have h : atZero K x = 0 := by
        rw [← res_germ, ← e, map_mul, RingHom.mem_ker.mp ht, zero_mul]
      have m := polynomialPair K x
      rw [h,map_zero,sub_zero] at m
      obtain ⟨a,b,rfl⟩ := Ideal.mem_span_pair.mp m
      apply (Ideal.mul_unit_mem_iff_mem _ (map_units (Germ K) y)).mp
      change t*germ K y.val ∈ _
      rw [e,map_add,map_mul,map_mul]
      exact Ideal.mem_span_pair.mpr ⟨_,_,rfl⟩
    · apply Ideal.span_le.mpr
      rintro _ (rfl|h)
      · rw [SetLike.mem_coe,RingHom.mem_ker,res_germ]
        simp [atZero]
      · obtain rfl := Set.mem_singleton_iff.mp h
        rw [SetLike.mem_coe,RingHom.mem_ker,res_germ]
        simp [atZero]

end Wach.Length