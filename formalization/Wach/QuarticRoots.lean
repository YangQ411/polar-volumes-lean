import Wach.QuarticBase
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Set.Card

noncomputable section
namespace Wach.Quartic
open Polynomial
open scoped Classical

variable {K : Type*} [Field K]

namespace Coeff
variable (L : Coeff K)

def poly : K[X] := Polynomial.C L.A*X^4 + Polynomial.C L.B*X^3 + Polynomial.C L.C*X^2 + Polynomial.C L.D*X + Polynomial.C L.E

theorem polyDegree (ha : L.A ≠ 0) : L.poly.natDegree = 4 := by
  unfold poly
  compute_degree!

theorem polyEval (s : K) : L.poly.eval s = L.value s := by
  simp [poly,value]

theorem polyDeriv (s : K) : L.poly.derivative.eval s = L.slope s := by
  norm_num [poly,slope,derivative_mul,derivative_X_pow]
  ring

theorem sep [IsAlgClosed K] (hd : L.disc ≠ 0) : L.poly.Separable := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).mpr
  intro s
  rw [coe_aeval_eq_eval,L.polyEval,L.polyDeriv]
  by_contra! hf
  exact L.simple hd s hf.1 hf.2

theorem roots [IsAlgClosed K] (ha : L.A ≠ 0) (hd : L.disc ≠ 0) :
    {s | L.value s = 0}.encard = 4 := by
  have h := L.sep hd
  have he : {s | L.value s = 0} = (↑L.poly.roots.toFinset : Set K) := by
    ext s
    simp [mem_roots h.ne_zero,IsRoot,L.polyEval]
  rw [he, Set.encard_coe_eq_coe_finsetCard, Multiset.toFinset_card_of_nodup (nodup_roots h),
    IsAlgClosed.card_roots_eq_natDegree, L.polyDegree ha]
  norm_num

end Coeff

namespace Pair
variable (L : Pair K)

theorem solve (hn : ∀ s, L.Q.value s = 0 → L.R s ≠ 0) (s t : K) :
    L.f s t = 0 ∧ L.g s t = 0 ↔ L.Q.value s = 0 ∧ t = L.P s / L.R s := by
  constructor
  · rintro ⟨hf,hg⟩
    have he : L.Q.value s = 0 := by rw [L.reduced s t hf,hg,mul_zero]
    refine ⟨he,(eq_div_iff (hn s he)).mpr ?_⟩
    rw [mul_comm]
    exact (sub_eq_zero.mp hf).symm
  · rintro ⟨he,rfl⟩
    have hr := hn s he
    have hf : L.f s (L.P s / L.R s) = 0 := by rw [f,mul_div_cancel₀ _ hr,sub_self]
    rw [L.reduced _ _ hf] at he
    exact ⟨hf,(mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hr)⟩

theorem count [IsAlgClosed K] (ha : L.Q.A ≠ 0) (hd : L.Q.disc ≠ 0)
    (hn : ∀ s, L.Q.value s = 0 → L.R s ≠ 0) :
    {z : K × K | L.f z.1 z.2 = 0 ∧ L.g z.1 z.2 = 0}.encard = 4 := by
  let lift : K → K × K := fun s => (s,L.P s / L.R s)
  have h : {z : K × K | L.f z.1 z.2 = 0 ∧ L.g z.1 z.2 = 0} =
      lift '' {s | L.Q.value s = 0} := by
    ext ⟨s,t⟩
    simp only [Set.mem_image,Set.mem_ofPred_eq,L.solve hn]
    constructor
    · rintro ⟨hs,rfl⟩
      exact ⟨s,hs,rfl⟩
    · rintro ⟨x,hx,e⟩
      cases e
      exact ⟨hx,rfl⟩
  have hi : Function.Injective lift := fun _ _ e => congrArg Prod.fst e
  rw [h,hi.encard_image,L.Q.roots ha hd]

theorem simple (hd : L.Q.disc ≠ 0) (s t : K) (hf : L.f s t = 0) (hg : L.g s t = 0) :
    L.J s t ≠ 0 := by
  have he : L.Q.value s = 0 := by rw [L.reduced s t hf,hg,mul_zero]
  have hs := L.Q.simple hd s he
  rw [L.determinant _ _ hf hg] at hs
  exact right_ne_zero_of_mul hs

end Pair
end Wach.Quartic
