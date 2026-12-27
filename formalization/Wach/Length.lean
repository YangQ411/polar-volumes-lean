import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace Wach.Length
open Ideal Module
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- Dimension of the actual quotient by the two elements, including finiteness. -/
def HasLength (K : Type*) [Field K] [Algebra K R] (x y : R) (n : ℕ) : Prop :=
  FiniteDimensional K (R ⧸ span ({x,y} : Set R)) ∧
  finrank K (R ⧸ span ({x,y} : Set R)) = n

theorem HasLength.symm {x y : R} {n : ℕ} (h : HasLength K x y n) :
    HasLength K y x n := by
  unfold HasLength
  rw [span_pair_comm]
  exact h

theorem HasLength.congr {x y u v : R} {n : ℕ} (h : HasLength K x y n)
    (e : span ({x,y} : Set R) = span ({u,v} : Set R)) :
    HasLength K u v n := by
  unfold HasLength
  rw [← e]
  exact h

/-- Every relation is Koszul. -/
def Regular (u v : R) : Prop :=
  ∀ p q, u*p = v*q → ∃ s, p = v*s ∧ q = u*s

theorem Regular.symm {x y : R} (h : Regular x y) : Regular y x := by
  intro p q e
  obtain ⟨s,hq,hp⟩ := h q p e.symm
  exact ⟨s,hp,hq⟩

theorem Regular.mul {x y z : R} (h : Regular x y) (h' : Regular x z) :
    Regular x (y*z) := by
  intro p q e
  obtain ⟨s,hp,hs⟩ := h p (z*q) (by linear_combination e)
  obtain ⟨t,rfl,rfl⟩ := h' s q hs.symm
  exact ⟨t,by rw [hp,mul_assoc],rfl⟩

theorem additivity {x y z : R} {m n : ℕ}
    (hp : Regular y z)
    (hxz : HasLength K x z m) (hyz : HasLength K y z n) :
    HasLength K (y*x) z (n+m) := by
  let I := span ({x,z} : Set R)
  let J := span ({y*x,z} : Set R)
  let L := span ({y,z} : Set R)
  have hJL : J ≤ L := by
    intro t ht
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp ht
    exact mem_span_pair.mpr ⟨a*x,b,by ring⟩
  let f₀ : R →ₗ[K] R ⧸ J := (Ideal.Quotient.mkₐ K J).toLinearMap.comp (LinearMap.mulLeft K y)
  have hf₀ : I.restrictScalars K ≤ f₀.ker := by
    intro t ht
    change (Ideal.Quotient.mk J) (y*t) = 0
    obtain ⟨a,b,rfl⟩ := mem_span_pair.mp (show t ∈ I from ht)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_pair.mpr ⟨a,y*b,by ring⟩)
  let f : (R ⧸ I) →ₗ[K] R ⧸ J := (I.restrictScalars K).liftQ f₀ hf₀
  let g := (Ideal.Quotient.factorₐ K hJL).toLinearMap
  have hf (t : R) : f (Ideal.Quotient.mk I t) = Ideal.Quotient.mk J (y*t) := rfl
  have hg (t : R) : g (Ideal.Quotient.mk J t) = Ideal.Quotient.mk L t := Ideal.Quotient.factor_mk hJL t
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [hf, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
    intro ht
    obtain ⟨a,b,e⟩ := mem_span_pair.mp ht
    obtain ⟨c,hc,_⟩ := hp (t-a*x) b (by linear_combination -e)
    exact mem_span_pair.mpr ⟨a,c,by linear_combination -hc⟩
  have sur : Function.Surjective g := Ideal.Quotient.factor_surjective hJL
  have ex : Function.Exact f g := by
    apply LinearMap.exact_of_comp_of_mem_range
    · apply LinearMap.ext
      intro w
      obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [LinearMap.comp_apply, hf, hg, LinearMap.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact mem_span_pair.mpr ⟨t,0,by ring⟩
    · intro w
      obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [hg, Ideal.Quotient.eq_zero_iff_mem]
      intro ht
      obtain ⟨a,b,rfl⟩ := mem_span_pair.mp ht
      refine ⟨Ideal.Quotient.mk I a, ?_⟩
      rw [hf, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact mem_span_pair.mpr ⟨0,-b,by ring⟩
  let : FiniteDimensional K (R ⧸ I) := hxz.1
  let : FiniteDimensional K (R ⧸ L) := hyz.1
  let : FiniteDimensional K (R ⧸ J) := Module.Finite.of_exact ex sur
  refine ⟨this, ?_⟩
  have he := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top, LinearMap.exact_iff.mp ex,
    LinearMap.finrank_range_of_inj inj] at he
  exact he.symm.trans (congrArg₂ Nat.add hyz.2 hxz.2)


theorem changeGenerators {u v x y : R} (a b c d : R)
    (hx : x = a*u + b*v) (hy : y = c*u + d*v) (hd : IsUnit (a*d-b*c)) :
    span ({x,y} : Set R) = span ({u,v} : Set R) := by
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv'.mp hd
  subst x y
  apply le_antisymm
  · intro t ht
    obtain ⟨s,r,rfl⟩ := mem_span_pair.mp ht
    exact mem_span_pair.mpr ⟨s*a+r*c,s*b+r*d,by ring⟩
  · intro t ht
    obtain ⟨s,r,rfl⟩ := mem_span_pair.mp ht
    exact mem_span_pair.mpr ⟨w*(s*d-r*c),w*(r*a-s*b),by linear_combination (s*u+r*v)*hw⟩

theorem Regular.change {u v x y : R} (huv : Regular u v) (a b c d : R)
    (hx : x = a*u + b*v) (hy : y = c*u + d*v) (hd : IsUnit (a*d-b*c)) : Regular x y := by
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv'.mp hd
  subst x y
  intro p q h
  obtain ⟨s,h₁,h₂⟩ := huv (a*p-c*q) (d*q-b*p) (by linear_combination h)
  refine ⟨s*w, ?_, ?_⟩
  · linear_combination w*d*h₁ + w*c*h₂ - p*hw
  · linear_combination w*b*h₁ + w*a*h₂ - q*hw

theorem lengthOne {u v : R} (ev : R →ₐ[K] K)
    (h : RingHom.ker ev = span ({u,v} : Set R)) :
    HasLength K u v 1 := by
  let f := (Ideal.Quotient.liftₐ (span ({u,v} : Set R)) ev (by
    intro t ht
    exact RingHom.mem_ker.mp (h.symm ▸ ht : t ∈ RingHom.ker ev))).toLinearMap
  have hf (t : R) : f (Ideal.Quotient.mk _ t) = ev t := rfl
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [hf, Ideal.Quotient.eq_zero_iff_mem, ← h]
    exact fun ht => ht
  have hsur : Function.Surjective f := fun t =>
    ⟨Ideal.Quotient.mk _ (algebraMap K R t), (hf _).trans (ev.commutes t)⟩
  exact ⟨Module.Finite.of_injective f hinj,
    (LinearEquiv.ofBijective f ⟨hinj, hsur⟩).finrank_eq.trans (finrank_self K)⟩

end Wach.Length