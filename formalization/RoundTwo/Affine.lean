import RoundTwo.DBase
import RoundTwo.AffineLeading
import RoundTwo.AffineRange

/-! # Exact affine dimension from absence of points at infinity -/

noncomputable section
namespace RoundTwo.Affine
open MvPolynomial Cyclic Rank
variable {K : Type} [Field K] {d : ℕ} {G H : MvPolynomial (Fin 3) K}

/-- In particular, neither dehomogenized form vanishes or drops degree. -/
theorem degrees (hd : 0 < d) (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0) :
    (Zchart G).totalDegree = d ∧ (Zchart H).totalDegree = d ∧
    IsRelPrime (leading G) (leading H) ∧ IsRelPrime G H := by
  have hc := leading_coprime no
  have hn := first_ne hd hh hc
  exact ⟨exact_degree hg hn,exact_degree hh (first_ne hd hg hc.symm),hc,ternary_coprime hg hn hc⟩

/-- Every stable graded piece maps bijectively onto the affine quotient. -/
def chartEquiv (hd : 0 < d) (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0)
    {k : ℕ} (hk : 2*d ≤ k) :
    Rank.Q G H d k ≃ₗ[K] (MvPolynomial (Fin 2) K ⧸ chartIdeal G H) := by
  have hc := leading_coprime no
  have hn := first_ne hd hh hc
  have hg0 : G ≠ 0 := fun e => hn (by rw [e,map_zero])
  have hh0 : H ≠ 0 := fun e => first_ne hd hg hc.symm (by rw [e,map_zero])
  have hs := toAffine_surjective hg hh hd hc hn hg0 hh0 (ternary_coprime hg hn hc) hk
  have he := (toAffine G H k).quotKerEquivOfSurjective hs
  rw [toAffine_ker hg hh hc hn (by omega)] at he
  exact he

theorem dimension_bounds (hd : 0 < d) (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0) :
    d^2 ≤ Module.finrank K (MvPolynomial (Fin 2) K ⧸ chartIdeal G H) ∧
    Module.finrank K (MvPolynomial (Fin 2) K ⧸ chartIdeal G H) ≤ d^2 := by
  have hc := leading_coprime no
  have hn := first_ne hd hh hc
  have hg0 : G ≠ 0 := fun e => hn (by rw [e,map_zero])
  have hh0 : H ≠ 0 := fun e => first_ne hd hg hc.symm (by rw [e,map_zero])
  let e := chartEquiv hd hg hh no (le_refl (2*d))
  let _ := Module.Finite.of_surjective e.toLinearMap e.surjective
  have r := finrank_Q hg hh hg0 hh0 (ternary_coprime hg hn hc) hd (le_refl (2*d))
  rw [← r]
  exact ⟨LinearMap.finrank_le_finrank_of_injective (f := e.toLinearMap) e.injective,
    LinearMap.finrank_le_finrank_of_injective (f := e.symm.toLinearMap) e.symm.injective⟩

theorem dimension (hd : 0 < d) (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0) :
    Module.Finite K (MvPolynomial (Fin 2) K ⧸ Ideal.span {Zchart G,Zchart H}) ∧
    Module.finrank K (MvPolynomial (Fin 2) K ⧸ Ideal.span {Zchart G,Zchart H}) = d^2 := by
  let e := chartEquiv hd hg hh no (le_refl (2*d))
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
    le_antisymm (dimension_bounds hd hg hh no).2 (dimension_bounds hd hg hh no).1⟩

theorem dimension_extension (L : Type) [Field L] [Algebra K L]
    (hd : 0 < d) (hg : G.IsHomogeneous d) (hh : H.IsHomogeneous d)
    (no : ∀ x : Fin 3 → AlgebraicClosure K, x 2 = 0 → aeval x G = 0 → aeval x H = 0 → x = 0) :
    let φ := MvPolynomial.map (algebraMap K L)
    Module.Finite L (MvPolynomial (Fin 2) L ⧸ chartIdeal (φ G) (φ H)) ∧
    Module.finrank L (MvPolynomial (Fin 2) L ⧸ chartIdeal (φ G) (φ H)) = d^2 := by
  let _ : Algebra K (AlgebraicClosure L) := ((algebraMap L (AlgebraicClosure L)).comp (algebraMap K L)).toAlgebra
  apply dimension hd (hg.map _) (hh.map _)
  intro x hz hy hz'
  have base (p : MvPolynomial (Fin 3) K) : aeval x (MvPolynomial.map (algebraMap K L) p) = aeval x p := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [map_C,aeval_C,aeval_C]; rfl
    | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp,map_X,aeval_X,aeval_X]
  rw [base] at hy hz'
  exact no_after_extension no x hz hy hz'

/-- Application to the actual affine algebra on any fiber with the boundary property. -/
theorem total {n : ℕ} {k : Type} [Field k] [CharZero k] {a : Gen.Index n → k × k}
    (ha : Gen.Boundary a) : Module.Finite k (Gen.A a) ∧
    Module.finrank k (Gen.A a) = (2*(n+3)-4)^2 := by
  have h (j : Fin 3) : (Gen.Fh a j).IsHomogeneous (2*(n+3)-4) := by
    simpa only [Fintype.card_fin] using
      homogeneous_Fh (Gen.σ n) a 0 j (by simp)
  have r := dimension (by omega) (h 0) (h 1) ha.infinity
  have h0 : Zchart (Gen.Fh a 0) = Gen.F a 0 := Zchart_Fh (Gen.σ n) a 0 0
  have h1 : Zchart (Gen.Fh a 1) = Gen.F a 1 := Zchart_Fh (Gen.σ n) a 0 1
  rw [h0,h1] at r
  exact r

theorem critical_degrees {n : ℕ} {k : Type} [Field k] [CharZero k] {a : Gen.Index n → k × k}
    (ha : Gen.Boundary a) (j : Fin 2) :
    Gen.F a j ≠ 0 ∧ (Gen.F a j).totalDegree = 2*(n+3)-4 := by
  have h (i : Fin 3) : (Gen.Fh a i).IsHomogeneous (2*(n+3)-4) := by
    simpa only [Fintype.card_fin] using
      homogeneous_Fh (Gen.σ n) a 0 i (by simp)
  have r := degrees (by omega) (h 0) (h 1) ha.infinity
  have h0 : Zchart (Gen.Fh a 0) = Gen.F a 0 := Zchart_Fh (Gen.σ n) a 0 0
  have h1 : Zchart (Gen.Fh a 1) = Gen.F a 1 := Zchart_Fh (Gen.σ n) a 0 1
  rw [h0,h1] at r
  have hj : (Gen.F a j).totalDegree = 2*(n+3)-4 := by
    fin_cases j
    · exact r.1
    · exact r.2.1
  refine ⟨fun he => ?_,hj⟩
  rw [he,totalDegree_zero] at hj
  omega

end RoundTwo.Affine
