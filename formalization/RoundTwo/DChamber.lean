import RoundTwo.DBase
import RoundTwo.Lines
import Results.StrictRows
import Results.FanExtreme

/-! # Realization of the strict chamber by polygons with the given normalized rows -/

noncomputable section
namespace RoundTwo.DChamber

open PolarVolumes.Area PolarVolumes.Incidence RoundTwo.Polygon

theorem chamber (n : ℕ) : IsOpen (strictRows (Gen.σ n)) ∧ (strictRows (Gen.σ n)).Nonempty :=
  ⟨strict_open _,_,strict_nonempty n⟩

theorem scaled {v w a : Plane} (hv : dot v a = 1) (hw : dot w a = 1) :
    outward v w = wedge v w • a := by
  apply plane_ext <;> simp [outward,wedge,dot] at *
  · linear_combination v 1 * hw - w 1 * hv
  · linear_combination w 0 * hv - v 0 * hw

theorem exposed_side {v w a x : Plane} (hv : dot v a = 1) (hw : dot w a = 1)
    (h : 0 < wedge v w) (hx : 0 < 1 - dot x a) : 0 < wedge (w-v) (x-v) := by
  rw [← delta,scaled hv hw]
  convert mul_pos h hx using 1
  simp [dot] at *
  linear_combination (wedge v w) * hv

variable {ι : Type} {σ : Equiv.Perm ι} {v : ι → Plane}

theorem injective (h : ∀ i, Edge v i (σ i)) (hw : ∀ i, 0 < wedge (v i) (v (σ i))) :
    Function.Injective v := by
  intro i j e
  by_contra hij
  by_cases hs : i = σ j
  · have he := hw j
    rw [← hs,e] at he
    simp [wedge,mul_comm] at he
  have he := (h j).2 i hij hs
  simp [turn,e,wedge] at he

variable [Fintype ι] [Nonempty ι] (hi : Function.Injective v)
  (h : ∀ i, Edge v i (σ i)) (hn : 3 ≤ Fintype.card ι)
local notation "Q" => fan hi σ h hn

omit [Nonempty ι] in
theorem slack_zero (i : ι) : (Q).slack i 0 = wedge (v i) (v (σ i)) := by
  change dot (v i) (outward (v i) (v (σ i))) - dot 0 (outward (v i) (v (σ i))) = _
  simp [dot,outward,wedge]
  ring

theorem inside (hw : ∀ i, 0 < wedge (v i) (v (σ i))) : 0 ∈ interior (Q).body := by
  exact ((Q).interior_iff _).mpr fun i => (slack_zero hi h hn i).symm ▸ hw i

def polar (i : ι) := (Q).normal (σ.symm i) 0

theorem tight (ho : 0 ∈ interior (Q).body) (i j : ι) :
    0 ≤ 1 - dot (polar hi h hn j) (v i) ∧
    (1 - dot (polar hi h hn j) (v i) = 0 ↔ j = i ∨ j = σ i) := by
  have ht := normalizedGap Q 0 (v i) ho (σ.symm j)
  rw [sub_zero] at ht
  change 1 - dot (polar hi h hn j) (v i) = _ at ht
  have hz := ((Q).interior_iff _).mp ho (σ.symm j)
  have he := Lines.endpoints hi h hn i (σ.symm j)
  rw [ht,div_eq_zero_iff,or_iff_left hz.ne',he.2,σ.apply_symm_apply,σ.eq_symm_apply]
  exact ⟨div_nonneg he.1 hz.le,by tauto⟩

theorem realize (n : ℕ) (a : Gen.Index n → ℝ × ℝ) (ha : a ∈ strictRows (Gen.σ n)) :
    ∃ P : Fan (Gen.Index n), P.next = Gen.σ n ∧ 0 ∈ interior P.body ∧ facets P 0 = a ∧
      Set.range P.p = P.body.extremePoints ℝ ∧ (∀ i, Edge P.p i (Gen.σ n i)) ∧
      ∀ i j, P.slack j (P.p i) = 0 ↔ i = j ∨ i = Gen.σ n j := by
  let τ := Gen.σ n
  let v : Gen.Index n → Plane := fun i => ![(a i).1,(a i).2]
  have hn : 3 ≤ Fintype.card (Gen.Index n) := by simp [Gen.Index]
  have h : ∀ i, Edge v i (τ i) := fun i => ⟨Cyclic.rotate_ne n i,ha.2 i⟩
  have hw : ∀ i, 0 < wedge (v i) (v (τ i)) := ha.1
  have hi := injective h hw
  have ho := inside hi h hn hw
  let u := polar hi h hn
  have hu (i) : 0 < wedge (u i) (u (τ i)) := by
    have e := Lines.adjacent hi h hn 0 ho (τ.symm i)
    rw [τ.apply_symm_apply] at e
    unfold u polar
    rw [τ.symm_apply_apply]
    exact e
  have he (i) : dot (u i) (v i) = 1 ∧ dot (u (τ i)) (v i) = 1 := by
    exact ⟨(sub_eq_zero.mp ((tight hi h hn ho i i).2.mpr (.inl rfl))).symm,
      (sub_eq_zero.mp ((tight hi h hn ho i (τ i)).2.mpr (.inr rfl))).symm⟩
  have ht (i) : Edge u i (τ i) := by
    refine ⟨(h i).1, fun j hji hjn => exposed_side (he i).1 (he i).2 (hu i) ?_⟩
    have e := tight hi h hn ho i j
    exact e.1.lt_of_ne fun eq => ((e.2.mp eq.symm).elim hji hjn)
  have hi' := injective ht hu
  refine ⟨fan hi' τ ht hn,rfl,inside hi' ht hn hu,?_,(Fan.extreme _).symm,ht,
    fun i j => (Lines.endpoints hi' ht hn i j).2⟩
  funext i
  change xy ((fan hi' τ ht hn).normal i 0) = a i
  rw [Fan.normal,slack_zero]
  change xy ((wedge (u i) (u (τ i)))⁻¹ • outward (u i) (u (τ i))) = a i
  rw [scaled (he i).1 (he i).2,inv_smul_smul₀ (hu i).ne']
  rfl

end RoundTwo.DChamber
