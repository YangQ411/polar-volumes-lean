import Wach.Closure
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Wach
open MvPolynomial Filter Topology

variable {n : ℕ} [NeZero n]

def line {K : Type*} [CommRing K] (x d : Pt K) (t : K) : Pt K :=
  (x.1+t*d.1,x.2+t*d.2)

theorem ofReal_line (x d : Pt ℝ) (t : ℝ) :
    line (mapPt Complex.ofRealHom x) (mapPt Complex.ofRealHom d) t =
    mapPt Complex.ofRealHom (line x d t) := by
  simp [line,mapPt]

namespace Frame
variable (P : Frame ℝ n)

theorem inside_exists (h : P.Genuine) : ∃ x, P.Inside x := by
  let u : Fin n → ℝ := fun _ => 1 / n
  have hn : (0 : ℝ) < n := by exact_mod_cast (NeZero.pos n)
  have hu : total u = 1 := by
    simp [u,total,nsmul_eq_mul,hn.ne']
  refine ⟨P.bary u, ?_⟩
  intro i
  have e : P.slack (P.bary u) i = ∑ j, u j * P.slack (P.v j) i := by
    simp only [slack,bary,dot,mul_add,Finset.sum_add_distrib, ← Finset.sum_mul]
    unfold total at hu
    rw [hu,one_mul]
    simp_rw [mul_left_comm (u _) (P.w i).1, mul_left_comm (u _) (P.w i).2,
      ← Finset.mul_sum]
  rw [e]
  have hp (j : Fin n) : 0 < u j := div_pos zero_lt_one hn
  apply Finset.sum_pos'
  · intro j _
    apply mul_nonneg (hp j).le
    by_cases a : i = j
    · rw [a,(h.incident j).1]
    by_cases b : i = j+1
    · rw [b,(h.incident j).2]
    exact (h.strict j i a b).le
  · have he : i+1+1 ≠ i := by
      intro hi
      rw [add_assoc] at hi
      have ho : (1 + 1 : Fin n) = 0 := add_left_cancel (hi.trans (add_zero i).symm)
      have hn3 := h.size
      have := congrArg Fin.val ho
      simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega),
        Nat.mod_eq_of_lt (show 2 < n by omega)] at this
    exact ⟨i+1,Finset.mem_univ _,mul_pos (hp (i+1)) (h.strict (i+1) i
      (step_ne h.size i).symm he.symm)⟩

omit [NeZero n] in
theorem inside_line (x d : Pt ℝ) (h : P.Inside x) :
    ∀ᶠ t : ℝ in 𝓝 0, P.Inside (line x d t) := by
  unfold Inside
  rw [Filter.eventually_all]
  intro i
  have hc : Continuous (fun t : ℝ => P.slack (line x d t) i) := by
    unfold slack line dot
    fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (by simpa [line] using h i))

variable (Q : Frame ℂ n)

theorem line_eval (x d : Pt ℂ) (c : ℂ) (F : MvPolynomial (Fin n) ℂ) :
    ∃ g : Polynomial ℂ, ∀ t : ℂ, g.eval t = eval (c • Q.Ai (line x d t)) F := by
  let L : Pt (Polynomial ℂ) := line (mapPt Polynomial.C x) (mapPt Polynomial.C d) Polynomial.X
  let a := (Q.map Polynomial.C).Ai L
  refine ⟨eval₂Hom Polynomial.C (fun i => Polynomial.C c * a i) F,fun t => ?_⟩
  change Polynomial.evalRingHom t _ = _
  rw [map_eval₂Hom]
  have ec : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
    ext; simp
  have ea (i : Fin n) : Polynomial.evalRingHom t (a i) = Q.Ai (line x d t) i := by
    unfold a
    rw [← map_Ai]
    have he : (Q.map Polynomial.C).map (Polynomial.evalRingHom t) = Q := by simp [map]
    rw [he]
    simp [L,mapPt,line,mul_comm t]
  rw [ec]
  have ce : ∀ z, Polynomial.evalRingHom t (Polynomial.C z) = z := by simp
  simp only [map_mul,ce,ea]
  rfl

theorem extend_line (x d : Pt ℂ) (c : ℂ) (F : MvPolynomial (Fin n) ℂ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, eval (c • Q.Ai (line x d t)) F = 0) :
    ∀ t : ℂ, eval (c • Q.Ai (line x d t)) F = 0 := by
  obtain ⟨g,hg⟩ := Q.line_eval x d c F
  let S : Set ℝ := {t | eval (c • Q.Ai (line x d t)) F = 0}
  have inf : S.Infinite := infinite_of_mem_nhds 0 h
  have hz : g = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (inf.image Complex.ofReal_injective.injOn).mono
    rintro _ ⟨t,ht,rfl⟩
    exact (hg t).trans ht
  intro t
  rw [← hg,hz,Polynomial.eval_zero]

end Frame
end Wach
