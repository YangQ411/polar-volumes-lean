import Wach.Cone

noncomputable section
namespace Wach
open Table
namespace Table
variable {K : Type*} [Field K]

def patch (d : K) (i : Fin 4) (a b : K) : Cells K :=
  ![![1,a,d*a*b,b],![b,1,a,b*a/d],![d*a*b,b,1,a],![a,a*b/d,b,1]] i

theorem patch_ok {d : K} (hd : d ≠ 0) (i : Fin 4) (a b : K) :
    let p := patch d i a b
    quad d p ∧ p i=1 ∧ p (i+1)=a ∧ p (i+3)=b := by
  fin_cases i <;> norm_num [patch,quad] <;> field_simp <;> ring

theorem patch_back {d : K} (hd : d ≠ 0) (i : Fin 4) (p : Cells K) (hp : quad d p)
    (h : p i=1) : patch d i (p (i+1)) (p (i+3)) = p := by
  unfold quad at hp
  fin_cases i <;> norm_num at h hp ⊢ <;> rw [h] at hp <;>
    funext j <;> fin_cases j <;> norm_num [patch,h] <;> field_simp <;>
    first | linear_combination hp | linear_combination -hp

theorem chartCoverage {d : K} (hd : d ≠ 0) (i : Fin 4) (p : Cells K)
    (hp : quad d p) (h : p i ≠ 0) :
    patch d i (p (i+1)/p i) (p (i+3)/p i) = fun j => p j/p i := by
  exact patch_back hd i (fun j => p j/p i)
    (by unfold quad at hp ⊢; field_simp; exact hp) (div_self h)
end Table

theorem R14_QUADRIC {K : Type*} [Field K] [Infinite K] (P : Frame K 4) (hk : ∀ i, P.k i ≠ 0) :
    let d := P.ratio
    d ≠ 0 ∧ (∀ x, P.Valid x → openPoint d (P.prob x)) ∧
    (∀ f g, vanishes d (f*g) → vanishes d f ∨ vanishes d g) ∧
    (∀ i a b, let p := patch d i a b
              quad d p ∧ p i=1 ∧ p (i+1)=a ∧ p (i+3)=b) ∧
    (∀ i p, quad d p → p i ≠ 0 →
      patch d i (p (i+1)/p i) (p (i+3)/p i) = fun j => p j/p i) := by
  have hd := P.ratio_ne hk
  exact ⟨hd,fun _ => P.containment hk,conePrime hd,patch_ok hd,chartCoverage hd⟩
end Wach
