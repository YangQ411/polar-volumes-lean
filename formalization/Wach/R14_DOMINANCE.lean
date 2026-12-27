import Wach.R14_QUADRIC
import Wach.Inverse
import Wach.Closure

noncomputable section
namespace Wach
open Table MvPolynomial
namespace Frame
variable {K : Type*} [Field K] (P : Frame K 4)

def cut (i : Fin 4) : Poly K :=
  X (i+1)*C (P.slack (P.v (i+1)) i) + X (i+2)*C (P.slack (P.v (i+2)) i)

def guardPoly : Poly K :=
  (∑ i : Fin 4, X i) * (∏ i : Fin 4, X i) * ∏ i, P.cut i

theorem guard_ok (hi : P.Incident) (p : Cells K) :
    eval p P.guardPoly ≠ 0 ↔ total p ≠ 0 ∧ (∀ i, p i ≠ 0) ∧
      ∀ i, P.slack (P.bary (normalized p)) i ≠ 0 := by
  have e : eval p P.guardPoly = total p*(∏ i, p i)*∏ i, eval p (P.cut i) := by
    simp [guardPoly,total]
  by_cases ht : total p = 0
  · simp [e,ht]
  have hn : total (normalized p)=1 := by
    unfold normalized total
    rw [← Finset.sum_div]
    exact div_self ht
  have f (i) : P.slack (P.bary (normalized p)) i = eval p (P.cut i) / total p := by
    rw [P.slack4 hi hn]
    simp [normalized,cut]
    field_simp
    <;> ring
  rw [e]
  simp only [f,ne_eq,mul_eq_zero,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,
     not_or,not_exists,div_eq_zero_iff]
  simp [ht]

theorem cone_quad [Infinite K] (hi : P.Incident) (hk : ∀ i, P.k i ≠ 0)
    (hu : ∃ x, P.Valid x) (p : Cells K) :
    ConeClosure P.rationalImage p ↔ quad P.ratio p := by
  constructor
  · intro h
    have z := h (X 0*X 2-C P.ratio*X 1*X 3) (by
      rintro _ ⟨x,hx,rfl⟩ c _
      have e := (P.containment hk hx).1
      unfold quad at e
      simp
      linear_combination c^2*e)
    simpa [quad,sub_eq_zero] using z
  · intro h f hf
    have he : vanishes P.ratio (P.guardPoly * f) := by
      intro q hq
      rw [map_mul]
      by_cases hg : eval q P.guardPoly=0
      · rw [hg,zero_mul]
      obtain ⟨ht,hn,hs⟩ := (P.guard_ok hi q).mp hg
      have ho : openPoint P.ratio (normalized q) := by
        refine ⟨?_,?_,fun i => div_ne_zero (hn i) ht⟩
        · unfold quad normalized
          field_simp
          exact hq
        · unfold total normalized
          rw [← Finset.sum_div]
          exact div_self ht
      have hm : normalized q ∈ P.rationalImage := (P.image hi hk _).mpr ⟨ho,hs⟩
      have hz := hf _ hm (total q) ht
      rw [show total q • normalized q = q by
        funext i; simp only [Pi.smul_apply,smul_eq_mul,normalized]; field_simp] at hz
      rw [hz,mul_zero]
    rcases conePrime (P.ratio_ne hk) _ _ he with hg|g
    · obtain ⟨x,hx⟩ := hu
      have ho := P.containment hk hx
      have en : normalized (P.prob x)=P.prob x := by funext i; simp [normalized,ho.2.1]
      have hh := (P.guard_ok hi _).mpr
        (show total (P.prob x) ≠ 0 ∧ _ from
          ⟨by rw [ho.2.1]; exact one_ne_zero,ho.2.2,by
            rw [en,P.precision (by decide) hi x hx.2]; exact hx.1⟩)
      exact False.elim (hh (hg _ ho.1))
    · exact g p h
end Frame

theorem R14_DOMINANCE {K : Type*} [Field K] [Infinite K] (P : Frame K 4)
    (hi : P.Incident) (hk : ∀ i, P.k i ≠ 0) (hu : ∃ x, P.Valid x) (p : Cells K) :
    (ConeClosure P.rationalImage p ↔ quad P.ratio p) ∧
    (AffClosure P.rationalImage p ↔ quad P.ratio p ∧ total p=1) ∧
    (p ∈ P.rationalImage ↔ openPoint P.ratio p ∧ ∀ i, P.slack (P.bary p) i ≠ 0) := by
  have e := P.cone_quad hi hk hu p
  refine ⟨e,?_,P.image hi hk p⟩
  have f (hp : total p=1) : quad P.ratio p ↔ AffClosure P.rationalImage p := by
    rw [← e,normalized_closure P.rationalImage_total p (by rw [hp]; exact one_ne_zero)]
    rw [show normalized p=p by funext i; simp [normalized,hp]]
  exact ⟨fun h => ⟨(f (P.closure_total p h)).mpr h,P.closure_total p h⟩,
    fun h => (f h.2).mp h.1⟩
end Wach
