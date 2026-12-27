import RoundTwo.DNodeLocal

/-! # Initial terms in the crossing ideal and survival of the mixed product -/
noncomputable section
namespace RoundTwo.DNode
open Gen MvPolynomial
open Cyclic (l)

variable {n : ℕ} {k : Type} [Field k] {a : Index n → k × k} {i j : Index n}
local notation "S" => MvPolynomial (Fin 2) k

def m (a : Index n → k × k) (i j : Index n) : Ideal S :=
  Ideal.span {l (a i), l (a j)}

theorem difference (ha : General a) (hij : i ≠ j) (p : S) :
    p - C (eval (cross a i j) p) ∈ m a i j := by
  let q := Ideal.Quotient.mkₐ k (m a i j)
  let f := (Algebra.ofId k (S ⧸ m a i j)).comp (aeval (cross a i j))
  have he : q = f := by
    apply map_ext (ha.pair i j hij)
    · change Ideal.Quotient.mk (m a i j) _ = algebraMap k (S ⧸ m a i j) (aeval (cross a i j) _)
      rw [aeval_eq_eval,left ha i j hij,map_zero,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    · change Ideal.Quotient.mk (m a i j) _ = algebraMap k (S ⧸ m a i j) (aeval (cross a i j) _)
      rw [aeval_eq_eval,right ha i j hij,map_zero,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change q _ = _
  rw [map_sub,sub_eq_zero,he]
  change algebraMap k (S ⧸ m a i j) (aeval (cross a i j) p) =
    algebraMap k (S ⧸ m a i j) (aeval (cross a i j) (C (eval (cross a i j) p)))
  rw [aeval_eq_eval,eval_C]

theorem leading (ha : General a) (hij : i ≠ j) (P U V : S) (r : ℕ)
    (hP : P = U*l (a i)^r + V*l (a j)^r) :
    P - (C (eval (cross a i j) U)*l (a i)^r + C (eval (cross a i j) V)*l (a j)^r)
      ∈ (m a i j)^(r+1) := by
  rw [pow_succ',hP,add_sub_add_comm,← sub_mul,← sub_mul]
  exact add_mem
    (Ideal.mul_mem_mul (difference ha hij U) (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) r))
    (Ideal.mul_mem_mul (difference ha hij V) (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) r))

variable [CharZero k]

theorem numerator_initial (ha : General a) (hij : i ≠ j) (hj : ¬ Adj i j) :
    ∃ α β : k, α ≠ 0 ∧ β ≠ 0 ∧
      N a - (C α*l (a i) + C β*l (a j)) ∈ (m a i j)^2 := by
  obtain ⟨A,B,hN,hA,hB⟩ := split ha hij hj
  refine ⟨_,_,hA,hB,?_⟩
  simpa only [pow_one] using leading ha hij (N a) A B 1
    (by rw [pow_one,pow_one,mul_comm A,mul_comm B]; exact hN)

theorem initial (ha : General a) (hij : i ≠ j) :
    ∃ α β : Fin 2 → k, α 0*β 1 - β 0*α 1 ≠ 0 ∧ ∀ s : Fin 2,
      F a s - (C (α s)*l (a i)^h i j + C (β s)*l (a j)^h i j) ∈ (m a i j)^(h i j+1) := by
  let u := l (a i)
  let v := l (a j)
  let W := rest a i j
  let x := cross a i j
  let ev := eval x
  suffices ∃ U V : Fin 2 → S,
      ev (U 0*V 1 - V 0*U 1) ≠ 0 ∧ ∀ s : Fin 2, F a s = U s*u^h i j + V s*v^h i j by
    obtain ⟨U,V,d,b⟩ := this
    refine ⟨ev ∘ U,ev ∘ V,?_,fun s => leading ha hij _ _ _ _ (b s)⟩
    simpa only [Function.comp_apply,map_sub,map_mul] using d
  have ht := transverse (x := x) (ha.pair i j hij)
  have hw := rest_ne ha hij
  have hu := left ha i j hij
  have hv := right ha i j hij
  have hD := denominator (a := a) hij
  by_cases e : Adj i j
  · let U := fun s => -(N a*W)*pderiv s v
    let V := fun s => -(N a*W)*pderiv s u + u*(W*pderiv s (N a)-N a*pderiv s W)
    refine ⟨U,V,?_,?_⟩
    · convert mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (neighbor_ne ha hij e) hw)) ht using 1
      simp only [U,V,W,u,v,ev,x,map_mul,map_sub,map_add,map_neg,hu]
      ring
    · intro s
      change equation (D a) (N a) s = _
      simp only [U,V,W,u,v,equation,hD,pderiv_mul,h,ite_eq_left e,pow_one]
      ring
  · obtain ⟨A,B,hN,hA,hB⟩ := split ha hij e
    let U := fun s => -(A*W)*pderiv s v + v*(W*pderiv s A-A*pderiv s W)
    let V := fun s => -(B*W)*pderiv s u + u*(W*pderiv s B-B*pderiv s W)
    refine ⟨U,V,?_,?_⟩
    · convert mul_ne_zero (mul_ne_zero (mul_ne_zero hA hB) (pow_ne_zero 2 hw)) ht using 1
      simp only [U,V,W,u,v,ev,x,map_mul,map_sub,map_add,map_neg,hu,hv]
      ring
    · intro s
      change equation (D a) (N a) s = _
      simp only [U,V,W,u,v,equation,hD,hN,map_add,pderiv_mul,h,ite_eq_right e]
      ring

omit [CharZero k] in
theorem mixed_ne (ha : General a) (hij : i ≠ j) (hj : ¬ Adj i j) :
    Ideal.Quotient.mk (J a i j) (l (a i)*l (a j)) ≠ 0 := by
  have hc := jet_coords ha hij hj
  intro he
  have he' := congrArg (jetMap ha hij hj) he
  rw [map_zero, ← Ideal.Quotient.mkₐ_eq_mk k,map_mul,map_mul,hc.1,hc.2] at he'
  exact Jets.uv_ne he'

theorem atEquiv_map (ha : General a) (hij : i ≠ j) (x : A a) :
    atEquiv ha hij (algebraMap (A a) (Localization.AtPrime (place ha hij)) x) =
      project ha hij x := by
  let _ : Algebra (A a) (S ⧸ J a i j) := (project ha hij).toRingHom.toAlgebra
  let _ : IsLocalization.AtPrime (S ⧸ J a i j) (place ha hij) := localization ha hij
  exact (IsLocalization.algEquiv (place ha hij).primeCompl
    (Localization.AtPrime (place ha hij)) (S ⧸ J a i j)).commutes x

theorem mixed_survives (ha : General a) (hij : i ≠ j) (hj : ¬ Adj i j) :
    algebraMap (A a) (Localization.AtPrime (place ha hij))
      (Ideal.Quotient.mk (I a) (l (a i)*l (a j))) ≠ 0 := by
  intro he
  have h := congrArg (atEquiv ha hij) he
  rw [atEquiv_map,map_zero] at h
  exact mixed_ne ha hij hj h

theorem rest_unit (ha : General a) (hij : i ≠ j) :
    IsUnit (algebraMap (A a) (Localization.AtPrime (place ha hij))
      (Ideal.Quotient.mk (I a) (rest a i j))) := by
  have h : Ideal.Quotient.mk (I a) (rest a i j) ∈ (place ha hij).primeCompl := by
    change value ha hij _ ≠ 0
    rw [value_mk]
    exact rest_ne ha hij
  exact IsLocalization.map_units (Localization.AtPrime (place ha hij)) ⟨_,h⟩

end RoundTwo.DNode
