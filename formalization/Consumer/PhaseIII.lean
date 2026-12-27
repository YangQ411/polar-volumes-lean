import RoundTwoPlus.Targets
import Consumer.Tests

/-! Downstream applications of the four geometric and extremal results. -/
noncomputable section
namespace Consumer
open RoundTwo RoundTwo.Gen RoundTwoPlus PolarVolumes.Incidence PolarVolumes.Area
open IntermediateField

/-- Protect a prescribed coordinate and the leading coefficient. Keep the minimizing
root and field identity through the integer dilation of exactly that polygon. -/
theorem successfulLift (k : ℕ) (i : Ix k) :
    ∃ (F : Polynomial (Params k)) (q : Index k → ℚ × ℚ) (P Q : Fan (Index k))
      (z : Plane) (M : ℕ), tupleEval ℚ q (MvPolynomial.X i) ≠ 0 ∧
      Realizes k q P ∧ z ∈ interior P.body ∧ IsMinOn P.polarArea (interior P.body) z ∧
      Polynomial.aeval (P.polarArea z) (fiberPolynomial k F q) = 0 ∧
      0 < M ∧ Clears P M ∧ Realizes k (divideRows k q M) Q ∧ IntegralVertices Q ∧
      ∃ w ∈ interior Q.body, IsMinOn Q.polarArea (interior Q.body) w ∧
        ℚ⟮Q.polarArea w⟯ = ℚ⟮P.polarArea z⟯ ∧
        Module.finrank ℚ ℚ⟮Q.polarArea w⟯ = budget (k+3) := by
  obtain ⟨F,q,hF,hq,hx,_,_⟩ := joint k i
  obtain ⟨P,h,_,_,_,z,hz,hm,_,hr,_,hd⟩ := rationalRealization k F _ q hF
    (mul_ne_zero hF.lead (MvPolynomial.X_ne_zero i)) hq
  obtain ⟨⟨M,hM,hc⟩,liftM⟩ := latticeScaling k q P h
  obtain ⟨Q,hQ,D,hI,_,_⟩ := liftM M hM hc
  exact ⟨F,q,P,Q,z,M,hx,h,hz,hm,hr,hM,hc,hQ,hI,((M : ℚ) : ℝ) • z,
    (D.interior_iff z).2 hz,(D.minimum z hz).2 hm,D.fields z hz,(D.degree z hz).trans hd⟩

/-- In every size add a genuinely new integral generator which is interior.
The convex hull, number of extremes and minimizing value are unchanged. -/
theorem redundantAttainment (k : ℕ) :
    ∃ s : Set Plane, s.Finite ∧ (∀ x ∈ s, ∀ j, ∃ a : ℤ, (a : ℝ) = x j) ∧
      (0 : Plane) ∈ s ∧ (0 : Plane) ∈ interior (convexHull ℝ s) ∧
      (0 : Plane) ∉ (convexHull ℝ s).extremePoints ℝ ∧
      Nonempty (Fin (k+3) ≃ (convexHull ℝ s).extremePoints ℝ) ∧
      ∃ w ∈ interior (convexHull ℝ s), IsMinOn (Minimum.area (convexHull ℝ s))
        (interior (convexHull ℝ s)) w ∧
        Module.finrank ℚ ℚ⟮Minimum.area (convexHull ℝ s) w⟯ = budget (k+3) := by
  obtain ⟨_,_,_,Q,_,_,_,_,_,_,_,_,_,hQ,hi,w,hw,hm,_,hd⟩ := successfulLift k (0,false)
  have hbody : convexHull ℝ (insert (0 : Plane) (Set.range Q.p)) = Q.body := by
    apply Set.Subset.antisymm
    · exact convexHull_min (Set.insert_subset (interior_subset hQ.zero)
        (subset_convexHull ℝ _)) (convex_convexHull ℝ _)
    · exact convexHull_mono (Set.subset_insert _ _)
  refine ⟨_,(Set.finite_range Q.p).insert 0,?_,Set.mem_insert _ _,?_⟩
  · rintro x (rfl|⟨i,rfl⟩) j
    · exact ⟨0,by simp⟩
    · exact hi i j
  rw [hbody]
  refine ⟨hQ.zero,?_,hQ.count,w,hw,hm,hd⟩
  rw [← hQ.extreme]
  rintro ⟨i,e⟩
  have t := (hQ.tight i i).mpr (Or.inl rfl)
  rw [e] at t
  exact ((Q.interior_iff 0).mp hQ.zero i).ne' t

theorem smallMaxima :
    IsGreatest (latticeDegrees 3) 1 ∧ IsGreatest (latticeDegrees 4) 4 ∧
    IsGreatest (latticeDegrees 5) 11 ∧ IsGreatest (latticeDegrees 6) 22 ∧
    IsGreatest (latticeDegrees 7) 37 ∧ IsGreatest (latticeDegrees 8) 56 :=
  ⟨RoundTwoPlus.maximum 3 (by decide), RoundTwoPlus.maximum 4 (by decide),
   RoundTwoPlus.maximum 5 (by decide), RoundTwoPlus.maximum 6 (by decide),
   RoundTwoPlus.maximum 7 (by decide), RoundTwoPlus.maximum 8 (by decide)⟩

/-- An alleged larger scalar degree would violate maximality. -/
theorem noAbove (n d : ℕ) (hn : 3 ≤ n)
    (hd : 2*(n:ℤ)^2 - 11*(n:ℤ) + 16 < (d:ℤ)) : d ∉ latticeDegrees n := by
  intro hm
  rw [← budgetFormula n hn] at hd
  exact hd.not_ge (Int.ofNat_le.mpr ((RoundTwoPlus.maximum n hn).2 hm))

/-- Every ball, even at a nonrational chamber center, has a genuine maximizer. -/
theorem inChamberBall (k : ℕ) (x : ↥(strictRows (σ k))) (ε : ℝ) (he : 0 < ε) :
    ∃ (q : Index k → ℚ × ℚ) (P : Fan (Index k)), dist (rowCast k q) x.val < ε ∧
      Realizes k q P ∧ ∃ w ∈ interior P.body, IsMinOn P.polarArea (interior P.body) w ∧
        IsGreatest (latticeDegrees (k+3)) (Module.finrank ℚ ℚ⟮P.polarArea w⟯) := by
  obtain ⟨q,⟨y,hy,hqy⟩,P,h,_,_,_,w,hw,hm,_,hd⟩ :=
    RoundTwoPlus.density k (Metric.ball x ε) Metric.isOpen_ball ⟨x, Metric.mem_ball_self he⟩
  refine ⟨q,P,?_,h,w,hw,hm,?_⟩
  · rw [← hqy]
    exact Metric.mem_ball.mp hy
  rw [hd]
  exact RoundTwoPlus.maximum (k+3) (by omega)

/-- An inverse first power cannot be the dilation law for doubling. -/
theorem wrongExponent {k : ℕ} {P Q : Fan (Index k)} (h : Dilation P Q 2)
    (z : Plane) (hz : z ∈ interior P.body) :
    Q.polarArea ((2 : ℝ) • z) ≠ (2 : ℝ)⁻¹ * P.polarArea z := by
  have e := h.area z hz
  norm_num at e ⊢
  linarith [Minimum.positive P z hz]

end Consumer
