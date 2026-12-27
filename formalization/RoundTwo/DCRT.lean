import RoundTwo.DBase
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Removing a finite collection of local factors from an affine algebra -/

noncomputable section
namespace RoundTwo.DCRT
open MvPolynomial
variable {k : Type} [Field k] {t : Type} [Fintype t]

abbrev R (k : Type) [Field k] := MvPolynomial (Fin 2) k
abbrev Away (I : Ideal (R k)) (s : R k) := Localization.Away (Ideal.Quotient.mk I s)

variable (I : Ideal (R k)) (s : (R k)) (J : t → Ideal (R k))

omit [Fintype t] in
theorem faithful
    (cover : ∀ x : Fin 2 → AlgebraicClosure k, (∀ f ∈ I, aeval x f = 0) →
      aeval x s = 0 → ∃ i : t, ∃ w : (R k), aeval x w ≠ 0 ∧ ∀ f ∈ J i, w*f ∈ I)
    (f : (R k)) (h : ∀ i, f ∈ J i) (hs : algebraMap (R k ⧸ I) (Away I s) (Ideal.Quotient.mk I f) = 0) : f ∈ I := by
  rw [IsLocalization.map_eq_zero_iff (.powers (Ideal.Quotient.mk I s))] at hs
  obtain ⟨⟨_,n,rfl⟩,hn⟩ := hs
  have he : s^n * f ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
    exact hn
  let L := I.colon ({f} : Set (R k))
  have mem (w : (R k)) : w ∈ L ↔ w * f ∈ I := Submodule.mem_colon_singleton
  by_contra bad
  have hl : L ≠ ⊤ := by
    intro eq
    have := (mem 1).mp (by rw [eq]; trivial)
    exact bad (by simpa using this)
  obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal L hl
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal (AlgebraicClosure k) hM
  have z (w : (R k)) (hw : w*f ∈ I) : aeval x w = 0 := by
    have := le ((mem w).mpr hw)
    rwa [hx,mem_vanishingIdeal_singleton_iff] at this
  have hz : aeval x s = 0 := by
    have hv := z _ he
    rw [map_pow] at hv
    exact eq_zero_of_pow_eq_zero hv
  obtain ⟨i,w,hw,ha⟩ := cover x (fun p hp => z p (I.mul_mem_right f hp)) hz
  exact hw (z w (ha f (h i)))

variable (le : ∀ i, I ≤ J i)
def mapAll : (R k ⧸ I) →ₐ[k] ((∀ i, (R k) ⧸ J i) × (Away I s)) :=
  (AlgHom.pi (fun i => Ideal.Quotient.factorₐ k (le i))).prod
    (IsScalarTower.toAlgHom k (R k ⧸ I) (Away I s))

theorem split [Module.Finite k (R k ⧸ I)]
    (cop : Pairwise (Function.onFun IsCoprime J))
    (kill : ∀ i, s^2 ∈ J i)
    (cover : ∀ x : Fin 2 → AlgebraicClosure k, (∀ f ∈ I, aeval x f = 0) →
      aeval x s = 0 → ∃ i : t, ∃ w : (R k), aeval x w ≠ 0 ∧ ∀ f ∈ J i, w*f ∈ I) :
    Function.Bijective (mapAll I s J le) := by
  let g := mapAll I s J le
  let l := algebraMap (R k ⧸ I) (Away I s)
  have fst (f : (R k)) (i : t) : (g (Ideal.Quotient.mk I f)).1 i = Ideal.Quotient.mk (J i) f := rfl
  have snd (x : (R k ⧸ I)) : (g x).2 = l x := rfl
  constructor
  · refine (injective_iff_map_eq_zero g).mpr ?_
    intro x hx
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply faithful I s J cover f
    · intro i
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact congrArg (fun y => y.1 i) hx
    · exact congrArg Prod.snd hx
  · let : IsArtinianRing (R k ⧸ I) := IsArtinianRing.of_finite k (R k ⧸ I)
    rintro ⟨y,z⟩
    obtain ⟨f,hf⟩ := Ideal.pi_quotient_surjective cop y
    have hu : IsUnit (l (Ideal.Quotient.mk I s) ^ 2) := (IsLocalization.Away.algebraMap_isUnit (Ideal.Quotient.mk I s)).pow 2
    obtain ⟨b,hb⟩ := (hu.dvd : l (Ideal.Quotient.mk I s) ^ 2 ∣ z - l (Ideal.Quotient.mk I f))
    obtain ⟨c,rfl⟩ := IsArtinianRing.localization_surjective (.powers (Ideal.Quotient.mk I s)) (Away I s) b
    obtain ⟨d,rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨Ideal.Quotient.mk I (f + s^2*d),Prod.ext ?_ ?_⟩
    · funext i
      rw [fst, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (kill i),zero_mul,add_zero]
      exact hf i
    · rw [snd,map_add,map_mul,map_pow,map_add,map_mul,map_pow]
      exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp hb).symm

theorem length [Module.Finite k (R k ⧸ I)] [∀ i, Module.Finite k ((R k) ⧸ J i)]
    (bij : Function.Bijective (mapAll I s J le)) :
    Module.Finite k (Away I s) ∧ Module.finrank k (R k ⧸ I) =
      (∑ i, Module.finrank k ((R k) ⧸ J i)) + Module.finrank k (Away I s) := by
  let e := AlgEquiv.ofBijective _ bij
  have := Module.Finite.of_surjective e.toLinearMap e.surjective
  have : Module.Finite k (Away I s) := Module.Finite.of_surjective
    (LinearMap.snd k (∀ i, (R k) ⧸ J i) (Away I s)) (fun v => ⟨(0,v),rfl⟩)
  refine ⟨inferInstance,?_⟩
  rw [e.toLinearEquiv.finrank_eq,Module.finrank_prod,Module.finrank_pi_fintype]

end RoundTwo.DCRT
