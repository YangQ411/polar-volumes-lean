import Sharp.TransLift

/-! A single progression in all framed parameters, with comparison to the
original scalar equation and evaluation on the entire valid fiber. -/
noncomputable section
namespace Sharp.Trans
open RoundTwo RoundTwo.Gen RoundTwoPlus Polynomial PolarVolumes.Incidence
variable {m : ℕ}

abbrev ev (s : Param m ℚ) := MvPolynomial.eval s
abbrev rat (s : Param m ℤ) : Param m ℚ := fun i => (s i : ℚ)

def avoid (b c : Params m) : Params m := guard m * b * c

structure Specialized (F U G : Polynomial (Params m)) (b c : Params m)
    (s : Param m ℚ) : Prop where
  regular : Regular s
  avoids : ev s (avoid b c) ≠ 0
  denom : ev s b ≠ 0
  content : ev s c ≠ 0
  leadU : ev s U.leadingCoeff ≠ 0
  leadG : ev s G.leadingCoeff ≠ 0
  leadF : tupleEval ℚ (row s) F.leadingCoeff ≠ 0
  comparison : C (ev s c) * G.map (ev s) = C (ev s b) * fiberPolynomial m F (row s)
  assoc : Associated (G.map (ev s)) (fiberPolynomial m F (row s))
  degreeG : (G.map (ev s)).natDegree = budget (m+3)
  irredG : Irreducible (G.map (ev s))
  degree : (fiberPolynomial m F (row s)).natDegree = budget (m+3)
  irreducible : Irreducible (fiberPolynomial m F (row s))
  valid : ∀ {L : Type} [Field L] [CharZero L] (x : L × L),
    let a : Index m → L × L := fun i => ((((row s) i).1 : L), (((row s) i).2 : L))
    Clearing.localized (σ m) a 0 x →
    aeval (Clearing.value (σ m) a 0 x) (fiberPolynomial m F (row s)) = 0

theorem Specialized.good {F U G : Polynomial (Params m)} {b c : Params m} {s : Param m ℚ}
    (h : Specialized F U G b c s) (hs : rowCast m (row s) ∈ strictRows (σ m)) :
    Good m F 1 (row s) :=
  ⟨hs,by simp,h.leadF,h.degree,h.irreducible,h.valid⟩

theorem specialize_at {e : K m ≃+* K m} {F U G : Polynomial (Params m)} {b c : Params m}
    (h : Cleared e F U G b c) {s : Param m ℚ} (hs : ev s (avoid b c) ≠ 0)
    (hd : (G.map (ev s)).natDegree = G.natDegree) (hi : Irreducible (G.map (ev s))) :
    Specialized F U G b c s := by
  have hf := hs
  rw [avoid,map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at hf
  obtain ⟨⟨hr,hb⟩,hc⟩ := hf
  have reg := (eval_guard s).mp hr
  have hl : ev s G.leadingCoeff ≠ 0 := (natDegree_map_eq_iff.mp hd).resolve_right h.positive.ne'
  have hlu : ev s U.leadingCoeff ≠ 0 := by
    rw [h.factor,leadingCoeff_mul,leadingCoeff_C,map_mul]
    exact mul_ne_zero hc hl
  have cmp : C (ev s c) * G.map (ev s) = C (ev s b) * fiberPolynomial m F (row s) := by
    rw [← map_C,← Polynomial.map_mul,← h.factor]
    exact h.evaluation s reg
  have assoc : Associated (G.map (ev s)) (fiberPolynomial m F (row s)) := by
    refine (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hc).map C)).trans ?_
    rw [cmp]
    exact (associated_unit_mul_right _ _ ((isUnit_iff_ne_zero.mpr hb).map C)).symm
  have deg := hd.trans h.degree
  have degF : (fiberPolynomial m F (row s)).natDegree = budget (m+3) :=
    (natDegree_eq_of_degree_eq (degree_eq_degree_of_associated assoc.symm)).trans deg
  have hfl : tupleEval ℚ (row s) F.leadingCoeff ≠ 0 :=
    (natDegree_map_eq_iff.mp (degF.trans h.original.degree.symm)).resolve_right h.original.positive.ne'
  refine ⟨reg,hs,hb,hc,hlu,hl,hfl,cmp,assoc,deg,hi,degF,assoc.irreducible hi,?_⟩
  intro L _ _ x a hx
  exact specializedEvaluate m F h.original.identity (row s) x hx

def Completes (a : ℕ) (ρ : Param m ℤ) : Prop :=
  ∀ x : Index m → ℤ, (∀ i : Index m, 2 < i.val → x i ≡ ρ (i,false) [ZMOD a]) →
    ∃ s : Param m ℤ, Class a ρ s ∧ ∀ i : Index m, 2 < i.val → s (i,false) = x i

theorem complete (a : ℕ) (ρ : Param m ℤ) : Completes a ρ := by
  intro x hx
  refine ⟨fun i => if 2 < i.1.val ∧ i.2 = false then x i.1 else ρ i,?_,?_⟩
  · rintro ⟨i,t⟩
    dsimp only
    split
    · rename_i ht
      rw [ht.2]
      exact hx i ht.1
    · exact Int.ModEq.refl _
  · intro i hi
    simp [hi]

structure Whole (F U G : Polynomial (Params m)) (b c : Params m)
    (a : ℕ) (ρ : Param m ℤ) : Prop where
  nonzero : avoid b c ≠ 0
  positive : 1 ≤ a
  horizontal : Completes a ρ
  every : ∀ s : Param m ℤ, Class a ρ s → Specialized F U G b c (rat s)

theorem whole {e : K m ≃+* K m} {F U G : Polynomial (Params m)} {b c : Params m}
    (h : Cleared e F U G b c) (hr : Regular (generic m)) :
    ∃ a : ℕ, ∃ ρ : Param m ℤ, Whole F U G b c a ρ := by
  have hg : avoid b c ≠ 0 := mul_ne_zero (mul_ne_zero (guard_ne hr) h.denom) h.content
  obtain ⟨a,ha,ρ,allT⟩ :=
    Pilot.progression m G h.primitive h.positive h.irreducible (avoid b c) hg
  refine ⟨a,ρ,hg,ha,complete a ρ,?_⟩
  intro s hs
  obtain ⟨h1,h2,h3⟩ := allT s hs
  exact specialize_at h h1 h2 h3

def Output (e : K m ≃+* K m) : Prop :=
  ∃ F U G : Polynomial (Params m), ∃ b c : Params m, Cleared e F U G b c ∧
    ∃ a : ℕ, ∃ ρ : Param m ℤ, Whole F U G b c a ρ

theorem transport (e : K m ≃+* K m)
    (he : ∀ i, e (generic m i) = flat (row (generic m)) i)
    (hr : Regular (generic m)) : Output e := by
  obtain ⟨F,hF⟩ := RoundTwoPlus.scalar m
  obtain ⟨U,G,b,c,h⟩ := lift e he hr F hF
  exact ⟨F,U,G,b,c,h,whole h hr⟩

theorem simple (e : K m ≃+* K m)
    (he : ∀ i, e (generic m i) = flat (row (generic m)) i)
    (hr : Regular (generic m)) :
    ∃ F : Polynomial (Params m), RoundTwoPlus.Relation m F ∧
      ∃ a : ℕ, 1 ≤ a ∧ ∃ ρ : Param m ℤ, ∀ s : Param m ℤ, Class a ρ s →
        let q := row (fun i => (s i : ℚ))
        Irreducible (fiberPolynomial m F q) ∧ (fiberPolynomial m F q).natDegree = budget (m+3) := by
  obtain ⟨F,U,G,b,c,h,a,ρ,H⟩ := transport e he hr
  exact ⟨F,h.original,a,H.positive,ρ,fun s hs =>
    ⟨(H.every s hs).irreducible,(H.every s hs).degree⟩⟩

#print axioms Sharp.Trans.lift
#print axioms Sharp.Trans.transport
#print axioms Sharp.Trans.simple
end Sharp.Trans
