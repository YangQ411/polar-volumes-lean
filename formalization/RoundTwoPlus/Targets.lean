import RoundTwoPlus.Realization
import RoundTwoPlus.Scaling
import RoundTwoPlus.Approximation

/-! The four registered arithmetic theorems. Their common input definitions are in Domain. -/
noncomputable section
namespace RoundTwoPlus
open RoundTwo RoundTwo.Gen PolarVolumes.Incidence PolarVolumes.Area IntermediateField

theorem rationalRealization (k : ℕ) (F : Polynomial (Params k)) (g : Params k)
    (q : Index k → ℚ × ℚ) (hF : Relation k F) (hg : g ≠ 0) (hq : Good k F g q) :
    ∃ P : Fan (Index k), Realizes k q P ∧ IsCompact P.body ∧
      Nonempty (Fin (k+3) ≃ P.body.extremePoints ℝ) ∧ EReal.MinimumOn (rowCast k q) P 0 ∧
      ∃ z ∈ interior P.body, IsMinOn P.polarArea (interior P.body) z ∧
        EReal.AtMinimum (rowCast k q) P 0 z ∧
        Polynomial.aeval (P.polarArea z) (fiberPolynomial k F q) = 0 ∧
        IsAlgebraic ℚ (P.polarArea z) ∧
        Module.finrank ℚ ℚ⟮P.polarArea z⟯ = budget (k+3) := by
  obtain ⟨P,h,H,w⟩ := realizeMinimum k F g q hF hg hq
  exact ⟨P,h,h.compact,h.count,H,w⟩

/-- Existence of a common denominator and transport for *every* positive clearing integer. -/
theorem latticeScaling (k : ℕ) (q : Index k → ℚ × ℚ) (P : Fan (Index k))
    (h : Realizes k q P) :
    (∃ M : ℕ, 0 < M ∧ Clears P M) ∧
    ∀ M : ℕ, 0 < M → Clears P M →
      ∃ Q : Fan (Index k), Realizes k (divideRows k q M) Q ∧ Dilation P Q M ∧
        IntegralVertices Q ∧ Nonempty (Fin (k+3) ≃ Q.body.extremePoints ℝ) ∧
        EReal.MinimumOn (rowCast k (divideRows k q M)) Q 0 := by
  refine ⟨denominator h,?_⟩
  intro M hM hc
  obtain ⟨Q,hQ,D⟩ := RoundTwoPlus.scale k q P h M (by exact_mod_cast hM)
  refine ⟨Q,hQ,D,?_,hQ.count,hQ.minimum⟩
  intro i j
  rw [D.points, Pi.smul_apply, smul_eq_mul, Rat.cast_natCast]
  exact hc i j

theorem budgetFormula (n : ℕ) (hn : 3 ≤ n) :
    (budget n : ℤ) = 2*(n:ℤ)^2 - 11*(n:ℤ) + 16 := by
  unfold budget
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hn]
  norm_num
  ring

theorem upper (n : ℕ) (hn : 3 ≤ n) : ∀ d ∈ latticeDegrees n, d ≤ budget n := by
  rintro d ⟨s,hs,hi,hd,hc,z,hz,hm,rfl⟩
  exact ((Bound.lattice hs hi hd hn hc).2 z hz hm).2.2.2.2.2

theorem attain (k : ℕ) : budget (k+3) ∈ latticeDegrees (k+3) := by
  obtain ⟨F,hF,spec⟩ := specialize k
  obtain ⟨q,hq⟩ := spec 1 one_ne_zero
  obtain ⟨P,h,_,_,_,z,hz,hm,_,_,_,degree⟩ :=
    rationalRealization k F 1 q hF one_ne_zero hq
  obtain ⟨⟨M,hM,hc⟩,allM⟩ := latticeScaling k q P h
  obtain ⟨Q,hQ,D,integ,count,_⟩ := allM M hM hc
  refine ⟨Set.range Q.p, Set.finite_range _, ?_, ⟨0,hQ.zero⟩, count, ((M : ℚ) : ℝ) • z,
    (D.interior_iff z).mpr hz, (D.minimum z hz).mpr hm, (D.degree z hz).trans degree⟩
  rintro _ ⟨i,rfl⟩
  exact integ i

theorem maximum (n : ℕ) (hn : 3 ≤ n) : IsGreatest (latticeDegrees n) (budget n) := by
  refine ⟨?_,fun {d} hd => upper n hn d hd⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact attain k

/-- Irreducibility is needed at the integral tuple, before geometric normalization. -/
theorem nearbySpecialization (k : ℕ) (F : Polynomial (Params k)) (hF : Relation k F)
    (U : Set ↥(strictRows (σ k))) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ q : Index k → ℚ × ℚ, Good k F 1 q ∧
      ∃ r : ℚ, 0 < r ∧ rowCast k (divideRows k q r) ∈ Subtype.val '' U := by
  obtain ⟨a,ha,b,allT⟩ :=
    Pilot.progression k F hF.primitive hF.positive hF.irreducible 1 one_ne_zero
  obtain ⟨t,ht,strict,r,hr,mem⟩ := approximate k a ha b U ho hu
  have he : (tupleEval ℚ (intRows k t)).toRingHom =
      MvPolynomial.eval (fun i => (t i : ℚ)) := Pilot.eval_rows k t
  obtain ⟨_,hd,hi⟩ := allT t ht
  rw [← he] at hd hi
  have hl := (Polynomial.natDegree_map_eq_iff.mp hd).resolve_right hF.positive.ne'
  refine ⟨intRows k t,⟨strict,by simp,hl,hd.trans hF.degree,hi,?_⟩,r,hr,mem⟩
  intro L _ _ x _ hx
  exact specializedEvaluate k F hF.identity _ x hx

theorem density (k : ℕ) (U : Set ↥(strictRows (σ k))) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ q : Index k → ℚ × ℚ, rowCast k q ∈ Subtype.val '' U ∧
      ∃ P : Fan (Index k), Realizes k q P ∧ IsCompact P.body ∧
        Nonempty (Fin (k+3) ≃ P.body.extremePoints ℝ) ∧ EReal.MinimumOn (rowCast k q) P 0 ∧
        ∃ z ∈ interior P.body, IsMinOn P.polarArea (interior P.body) z ∧
          IsAlgebraic ℚ (P.polarArea z) ∧
          Module.finrank ℚ ℚ⟮P.polarArea z⟯ = budget (k+3) := by
  obtain ⟨F,hF⟩ := scalar k
  obtain ⟨q,hq,r,hr,mem⟩ := nearbySpecialization k F hF U ho hu
  obtain ⟨P,h,_,_,_,z,hz,hm,_,_,ha,degree⟩ :=
    rationalRealization k F 1 q hF one_ne_zero hq
  obtain ⟨Q,hQ,D⟩ := RoundTwoPlus.scale k q P h r hr
  refine ⟨divideRows k q r,mem,Q,hQ,hQ.compact,hQ.count,hQ.minimum,(r : ℝ) • z,
    (D.interior_iff z).mpr hz,(D.minimum z hz).mpr hm,?_,(D.degree z hz).trans degree⟩
  rw [D.area z hz]
  have e : ((r : ℝ)⁻¹ ^ 2) = algebraMap ℚ ℝ (r⁻¹ ^ 2) := by simp
  rw [e]
  exact (Transfer.rescale (P.polarArea z) (r⁻¹ ^ 2) (by positivity)).2.2.mp ha

end RoundTwoPlus
