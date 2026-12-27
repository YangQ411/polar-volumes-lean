import Sharp.Triangle
import Sharp.Chamber
import Sharp.Recovery
noncomputable section
namespace Sharp
open RoundTwo.Gen PolarVolumes.Area RoundTwo PolarVolumes.Incidence IntermediateField Set
variable {m : ℕ}

def Witness (n : ℕ) (P : Set Plane) (z : Plane) : Prop :=
  InClass n true P ∧ (∃! y, Cov.minAt P y) ∧ Cov.minAt P z ∧
    IsAlgebraic ℚ (Minimum.area P z) ∧ Module.finrank ℚ ℚ⟮Minimum.area P z⟯ = budget n

structure Actual (F : Polynomial (Params m)) (s : Param m ℤ) (h : Chamber s)
    (w z : Plane) : Prop where
  relation : RoundTwoPlus.Relation m F
  fiber : RoundTwoPlus.Good m F 1 (row (asQ s))
  unique : ∃! y, Cov.minAt (hull (moved s)) y
  minimum : Cov.minAt (hull (moved s)) w
  localized : EReal.AtMinimum (RoundTwoPlus.rowCast m (row (asQ s))) (asFan h.turns) 0 w
  root : Polynomial.aeval (Minimum.area (hull (moved s)) w)
    (RoundTwoPlus.fiberPolynomial m F (row (asQ s))) = 0
  algebraic : IsAlgebraic ℚ (Minimum.area (hull (moved s)) w)
  degree : Module.finrank ℚ ℚ⟮Minimum.area (hull (moved s)) w⟯ = budget (m+3)
  correspondence : Cov.act (mat s) (vec s) z = w
  scale : Minimum.area (hull (moved s)) w = Minimum.area (hull (point s)) z / |(mat s).det|
  fields : Cov.sameField (Minimum.area (hull (point s)) z) (Minimum.area (hull (moved s)) w)
  original : Witness (m+3) (hull (point s)) z

theorem identify {F : Polynomial (Params m)} {s : Param m ℤ} (h : Chamber s)
    (hf : RoundTwoPlus.Relation m F) (hg : RoundTwoPlus.Good m F 1 (row (asQ s))) :
    ∃ w z, Actual F s h w z := by
  have H := h.realFan.minimum
  obtain ⟨w,⟨hw,hm⟩,_⟩ := H.unique
  have ha := H.at_min w hw hm
  have root : Polynomial.aeval ((asFan h.turns).polarArea w)
      (RoundTwoPlus.fiberPolynomial m F (row (asQ s))) = 0 := by
    rw [← ha.value]
    exact hg.valid (xy (w - 0)) ha.valid
  obtain ⟨hal,hdeg⟩ := RoundTwoPlus.rootDegree m _ hg.irreducible hg.degree _ root
  have hd : (mat s).det ≠ 0 := by rw [mat_det]; exact_mod_cast h.positive.ne'
  have hq : ∃ d : ℚ, (d : ℝ) = (mat s).det :=
    ⟨(det (get s (iO m)) (get s (iX m)) : ℤ),by rw [mat_det]; simp⟩
  have hb := Cov.back (mat s) (vec s) (hull (point s)) hd hq (w := w)
  have hu := Cov.change_unique (mat s) (vec s) (hull (point s)) hd
  rw [image_eq] at hb hu
  obtain ⟨z,hz,hmin,he,hs,hfie⟩ := hb hw hm
  obtain ⟨hp,hc⟩ := model h.strict
  exact ⟨w,z,hf,hg,H.unique,⟨hw,hm⟩,ha,root,hal,hdeg,he,hs,hfie,
    ⟨point s,rfl,hp,fun _ => hc⟩,hu.mpr H.unique,⟨hz,hmin⟩,hfie.2.2.mpr hal,
    hfie.2.1.trans hdeg⟩

theorem minimizing (m : ℕ) (hm : 1 ≤ m) :
    ∃ e : K m ≃+* K m, (∀ i, e (generic m i) = flat (row (generic m)) i) ∧
    ∃ F U G : Polynomial (Params m), ∃ b c : Params m, Trans.Cleared e F U G b c ∧
    ∃ a : ℕ, ∃ ρ : Param m ℤ, Trans.Whole F U G b c a ρ ∧
    ∃ s : Param m ℤ, Class a ρ s ∧ ∃ h : Chamber s, ∃ w z, Actual F s h w z := by
  obtain ⟨e,he,F,U,G,b,c,h,a,ρ,H⟩ := progression m hm
  obtain ⟨s,hc,hs⟩ := chamber m a H.positive ρ
  exact ⟨e,he,F,U,G,b,c,h,a,ρ,H,s,hc,hs,
    identify hs h.original ((H.every s hc).good hs.realFan.strict)⟩

#print axioms minimizing

/-- The unit triangle is included explicitly, with its center and ordinary area. -/
theorem attainment (n : ℕ) (hn : 3 ≤ n) :
    (∃ P z, Witness n P z) ∧
    Witness 3 (hull (point (0 : Param 0 ℤ))) ![1/3,1/3] ∧
    Minimum.area (hull (point (0 : Param 0 ℤ))) ![1/3,1/3] = 27/2 := by
  obtain ⟨hc,hu,hm,hv,ha,hd⟩ := triangle
  have ht : Witness 3 (hull (point (0 : Param 0 ℤ))) ![1/3,1/3] :=
    ⟨hc,hu,hm,ha,hd⟩
  refine ⟨?_,ht,hv⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  by_cases h : m = 0
  · subst m
    exact ⟨_,_,ht⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hw⟩ := minimizing m (by omega)
  exact ⟨_,_,hw.original⟩

theorem unitMaximum (n : ℕ) (hn : 3 ≤ n) :
    IsGreatest (degrees n true) (budget n) ∧
    (budget n : ℤ) = 2*(n:ℤ)^2 - 11*(n:ℤ) + 16 := by
  obtain ⟨P,z,hp,_,⟨hz,hm⟩,_,hd⟩ := (attainment n hn).1
  exact ⟨⟨⟨P,hp,z,hz,hm,hd⟩,fun d h => RoundTwoPlus.upper n hn d (subset_lattice n true h)⟩,
    RoundTwoPlus.budgetFormula n hn⟩

theorem primitiveMaximum (n : ℕ) (hn : 3 ≤ n) :
    IsGreatest (degrees n false) (budget n) ∧
    (budget n : ℤ) = 2*(n:ℤ)^2 - 11*(n:ℤ) + 16 :=
  ⟨⟨inclusion n (unitMaximum n hn).1.1,
    fun d h => RoundTwoPlus.upper n hn d (subset_lattice n false h)⟩,
    RoundTwoPlus.budgetFormula n hn⟩

#print axioms attainment
#print axioms unitMaximum
#print axioms primitiveMaximum
end Sharp
