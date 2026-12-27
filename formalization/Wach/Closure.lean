import Wach.R13_PRECISION
import Wach.Scores
import Mathlib.Algebra.MvPolynomial.Eval

noncomputable section
namespace Wach
open MvPolynomial
variable {K : Type*} [Field K] {n : ℕ}

def AffClosure (S : Set (Fin n → K)) (p : Fin n → K) : Prop :=
  ∀ F : MvPolynomial (Fin n) K, (∀ q ∈ S, eval q F = 0) → eval p F = 0

def ConeClosure (S : Set (Fin n → K)) (p : Fin n → K) : Prop :=
  ∀ F : MvPolynomial (Fin n) K, (∀ q ∈ S, ∀ c : K, c ≠ 0 → eval (c • q) F = 0) → eval p F = 0

theorem homogeneous_lift (F : MvPolynomial (Fin n) K) :
    ∃ m : ℕ, ∃ G : MvPolynomial (Fin n) K, ∀ p : Fin n → K,
      total p = 1 → ∀ c : K, eval (c • p) G = c^m * eval p F := by
  let S : MvPolynomial (Fin n) K := ∑ i, X i
  have hs (p : Fin n → K) (h : total p = 1) (c : K) : eval (c • p) S = c := by
    simp only [S,map_sum,eval_X,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact (congrArg (c * ·) h).trans (mul_one _)
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0,C a,by intros; simp⟩
  | add p q hp hq =>
    obtain ⟨a,f,hf⟩ := hp
    obtain ⟨b,g,hg⟩ := hq
    refine ⟨a+b,f*S^b+g*S^a,fun x hx c => ?_⟩
    simp only [map_add,map_mul,map_pow,hs x hx,hf x hx,hg x hx,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a,f,hf⟩ := hp
    refine ⟨a+1,f*X i,fun x hx c => ?_⟩
    simp only [map_mul,eval_X,Pi.smul_apply,smul_eq_mul,hf x hx,pow_succ]
    ring

theorem normalized_closure {S : Set (Fin n → K)} (hs : ∀ p ∈ S, total p = 1)
    (q : Fin n → K) (hq : total q ≠ 0) :
    ConeClosure S q ↔ AffClosure S (normalized q) := by
  have hn : total (normalized q) = 1 := by
    unfold normalized total
    rw [← Finset.sum_div]
    exact div_self hq
  have he : total q • normalized q = q := by
    ext i
    simp [normalized]
    field_simp
  constructor
  · intro h F hf
    obtain ⟨m,G,hg⟩ := homogeneous_lift F
    have t := h G (fun p hp c _ => by rw [hg p (hs p hp),hf p hp,mul_zero])
    have eq := hg _ hn (total q)
    rw [he,t] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ hq)
  · intro h F hf
    let G := eval₂Hom C (fun i => C (total q) * X i) F
    have eg (p : Fin n → K) : eval p G = eval (total q • p) F := by
      unfold G
      rw [map_eval₂Hom]
      have ec : (eval p).comp (C : K →+* MvPolynomial (Fin n) K) = RingHom.id _ := by
        ext; simp
      rw [ec]
      simp only [map_mul,eval_C,eval_X]
      rfl
    have t := h G (fun p hp => by rw [eg]; exact hf p hp _ hq)
    rw [eg,he] at t
    exact t

variable [NeZero n]
namespace Frame
variable (P : Frame K n)

def rationalImage : Set (Fin n → K) := P.prob '' {x | P.Valid x}
def modelOpen (p : Fin n → K) : Prop := AffClosure P.rationalImage p ∧ ∀ i, p i ≠ 0

theorem rationalImage_total (q : Fin n → K) (hq : q ∈ P.rationalImage) : total q = 1 := by
  obtain ⟨x,hx,rfl⟩ := hq
  exact P.partition hx.2

theorem closure_total (p : Fin n → K) (h : AffClosure P.rationalImage p) : total p = 1 := by
  let F : MvPolynomial (Fin n) K := (∑ i, X i) - 1
  have he (q : Fin n → K) : eval q F = total q - 1 := by simp [F,total]
  exact sub_eq_zero.mp ((he p).symm.trans (h F (fun q hq => by
    rw [he,P.rationalImage_total q hq,sub_self])))

end Frame
end Wach
