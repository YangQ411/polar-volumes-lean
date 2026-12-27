import Wach.LengthActual
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace Wach.Bound
open MvPolynomial Length
variable {K : Type} [Field K]

def tr (x : Fin 2 → K) : Plane K →ₐ[K] Plane K := aeval (fun i => C (x i) + X i)

theorem tr_eval (x y : Fin 2 → K) (p : Plane K) :
    aeval y (tr x p) = aeval (x+y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [tr]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,map_mul]; simp [tr]

theorem tr_bij (x : Fin 2 → K) : Function.Bijective (tr x) := by
  have e (u v : Fin 2 → K) (h : u + v = 0) (p : Plane K) :
      tr v (tr u p) = p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [tr]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp =>
      have e := congrFun h i
      rw [map_mul,map_mul,hp]
      unfold tr
      rw [aeval_X,map_add,aeval_C,aeval_X,algebraMap_eq,← add_assoc,← map_add,
        show u i + v i = 0 from e,map_zero,zero_add]
  exact ⟨Function.LeftInverse.injective (g := tr (-x)) (e x (-x) (add_neg_cancel _)),
    fun p => ⟨_,e (-x) x (neg_add_cancel _) p⟩⟩

variable (I : Ideal (Plane K)) (x : Fin 2 → K)

def shifted : Ideal (Germ K) := (I.map (tr x)).map (germ K)

def toLocal : Plane K →ₐ[K] Germ K ⧸ shifted I x :=
  (Ideal.Quotient.mkₐ K _).comp ((Frame.locMap K).comp (tr x))

def J : Ideal (Plane K) := RingHom.ker (toLocal I x)

theorem mem_J (p : Plane K) :
    p ∈ J I x ↔ ∃ r, aeval x r ≠ 0 ∧ r * p ∈ I := by
  change Ideal.Quotient.mk _ (germ K (tr x p)) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  unfold shifted germ
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (point K).primeCompl]
  have hx (r : Plane K) : tr x r ∈ (point K).primeCompl ↔ aeval x r ≠ 0 := by
    change aeval (0 : Fin 2 → K) (tr x r) ≠ 0 ↔ _
    rw [tr_eval,add_zero]
  constructor
  · rintro ⟨s,hs,hp⟩
    obtain ⟨r,rfl⟩ := (tr_bij x).2 s
    obtain ⟨f,hf,e⟩ := (Ideal.mem_map_iff_of_surjective _ (tr_bij x).2).mp hp
    rw [← map_mul] at e
    exact ⟨r,(hx r).mp hs,(tr_bij x).1 e ▸ hf⟩
  · rintro ⟨r,hr,hp⟩
    exact ⟨tr x r,(hx r).mpr hr,(Ideal.mem_map_iff_of_surjective _ (tr_bij x).2).mpr
      ⟨r*p,hp,map_mul _ _ _⟩⟩

theorem le_J : I ≤ J I x := fun p hp =>
  (mem_J I x p).mpr ⟨1,by simp,by simpa using hp⟩

variable [fin : Module.Finite K (Plane K ⧸ I)]
include fin

theorem stabilize (s : Plane K) : ∃ (n : ℕ) (r : Plane K), (1-s*r) * s^n ∈ I := by
  let : IsArtinianRing (Plane K ⧸ I) := IsArtinianRing.of_finite K _
  obtain ⟨n,b,hb⟩ := IsArtinian.exists_pow_succ_smul_dvd (Ideal.Quotient.mk I s) (1 : Plane K ⧸ I)
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [smul_eq_mul,smul_eq_mul,pow_succ,mul_one] at hb
  refine ⟨n,r,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul,map_sub,map_one,map_mul,map_pow]
  linear_combination -hb

theorem nilAt (s : Plane K) (hs : aeval x s = 0) : ∃ n : ℕ, s^n ∈ J I x := by
  obtain ⟨n,r,hr⟩ := stabilize I s
  exact ⟨n,(mem_J I x _).mpr ⟨1-s*r,by rw [map_sub,map_one,map_mul,hs,zero_mul,sub_zero]; exact one_ne_zero,hr⟩⟩

theorem local_surj : Function.Surjective (toLocal I x) := by
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨⟨p,s⟩,e⟩ := IsLocalization.surj (point K).primeCompl a
  obtain ⟨p',hp⟩ := (tr_bij x).2 p
  obtain ⟨s',hs⟩ := (tr_bij x).2 s.val
  have ns : aeval x s' ≠ 0 := by
    have h : atZero K s.val ≠ 0 := s.property
    simpa only [atZero,← hs,tr_eval,add_zero] using h
  obtain ⟨n,r,hr⟩ := stabilize I s'
  have ht : toLocal I x (1-s'*r) = 0 := by
    change 1-s'*r ∈ J I x
    exact (mem_J I x _).mpr ⟨s'^n,by rw [map_pow]; exact pow_ne_zero _ ns,by rwa [mul_comm]⟩
  rw [map_sub,map_one,map_mul,sub_eq_zero] at ht
  refine ⟨p'*r,?_⟩
  have eq : Ideal.Quotient.mk (shifted I x) a * toLocal I x s' = toLocal I x p' := by
    change Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ (germ K (tr x s')) =
      Ideal.Quotient.mk _ (germ K (tr x p'))
    rw [hs,hp,← map_mul]
    exact congrArg _ e
  rw [map_mul,← eq,mul_assoc,← ht,mul_one]

def localEquiv : (Plane K ⧸ J I x) ≃ₐ[K] (Germ K ⧸ shifted I x) :=
  Ideal.quotientKerAlgEquivOfSurjective (local_surj I x)

theorem cop_J {y : Fin 2 → K} (hne : x ≠ y) : IsCoprime (J I x) (J I y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let s : Plane K := X i - C (x i)
  have sx : aeval x s = 0 := by simp [s]
  have sy : aeval y s ≠ 0 := by simpa [s,sub_ne_zero] using hi.symm
  obtain ⟨n,r,hr⟩ := stabilize I s
  have a : s^n ∈ J I x := (mem_J I x _).mpr
    ⟨1-s*r,by rw [map_sub,map_one,map_mul,sx,zero_mul,sub_zero]; exact one_ne_zero,hr⟩
  obtain ⟨m,b,hb⟩ := stabilize I (s^n)
  have b' : 1-s^n*b ∈ J I y := (mem_J I y _).mpr
    ⟨(s^n)^m,by rw [map_pow,map_pow]; exact pow_ne_zero _ (pow_ne_zero _ sy),by rwa [mul_comm]⟩
  exact Ideal.isCoprime_iff_exists.mpr ⟨_,(J I x).mul_mem_right b a,_,b',by ring⟩

end Wach.Bound
