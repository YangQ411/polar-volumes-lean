import RoundTwo.Polygon
import Results.Model
import RoundTwo.CyclicRestriction
import RoundTwo.JetsInterpolation

open PolarVolumes.Area PolarVolumes.Incidence RoundTwo.Polygon
open Equiv MvPolynomial
noncomputable section
namespace RoundTwo.Lines

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Plane} {σ : Perm ι}
  (hi : Function.Injective v) (h : ∀ i, Edge v i (σ i)) (hn : 3 ≤ Fintype.card ι)
  (o : Plane)
local notation "F" => fan hi σ h hn

theorem endpoints (i j : ι) : 0 ≤ (F).slack j (v i) ∧
    ((F).slack j (v i) = 0 ↔ i = j ∨ i = σ j) := by
  refine ⟨sub_nonneg.mpr ((F).support _ _),?_⟩
  change dot (v j) (outward (v j) (v (σ j))) - dot (v i) (outward (v j) (v (σ j))) = 0 ↔ _
  rw [delta]
  constructor
  · intro he
    by_contra! hne
    exact ((h j).2 i hne.1 hne.2).ne' he
  rintro (rfl|rfl) <;> simp [wedge,mul_comm]

theorem adjacent (ho : o ∈ interior (F).body) (i : ι) :
    0 < Cyclic.det (facets F o i) (facets F o (σ i)) := by
  have ht := (F).normal_det o (σ i)
  have hp := (F).pos (σ i)
  have hz := ((F).interior_iff _).mp ho
  have hd := div_pos hp (mul_pos (hz ((F).prev (σ i))) (hz (σ i)))
  rw [← ht] at hd
  change 0 < wedge ((F).normal (σ.symm (σ i)) o) ((F).normal (σ i) o) at hd
  rw [σ.symm_apply_apply] at hd
  exact hd

theorem dual (ho : o ∈ interior (F).body) :
    Exposed (fun i => (F).normal i o) := by
  intro i
  refine ⟨(o-v i)+(o-v (σ i)),fun j hji => ?_⟩
  have hit : (F).slack i (v i) = 0 := (endpoints hi h hn i i).2.mpr (.inl rfl)
  have hin : (F).slack i (v (σ i)) = 0 := (endpoints hi h hn _ i).2.mpr (.inr rfl)
  have h₁ := endpoints hi h hn i j
  have h₂ := endpoints hi h hn (σ i) j
  have hp : 0 < (F).slack j (v i) + (F).slack j (v (σ i)) := by
    rcases lt_or_eq_of_le h₁.1 with ha|ha
    · exact add_pos_of_pos_of_nonneg ha h₂.1
    rcases lt_or_eq_of_le h₂.1 with hb|hb
    · exact add_pos_of_nonneg_of_pos h₁.1 hb
    have hj := (h₁.2.mp ha.symm).resolve_left hji.symm
    have hk := (h₂.2.mp hb.symm).resolve_right (σ.injective.ne hji.symm)
    exact (different h hn i (hk.trans (σ.eq_symm_apply.mpr hj.symm))).elim
  have hz := ((F).interior_iff _).mp ho
  have ht (k l : ι) : dot ((F).normal k o) (o-v l) = (F).slack k (v l) / (F).slack k o - 1 := by
    simp only [Fan.normal,dot,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    have hk := (hz k).ne'
    field_simp [hk]
    simp only [Fan.slack,dot]
    ring
  rw [Fan.dot_sub,dot_add,dot_add,ht,ht,ht,ht,hit,hin,zero_div] <;>
    (have hd := div_pos hp (hz j); rw [add_div] at hd; linarith)

theorem general (ho : o ∈ interior (F).body) {i j k : ι} (a : i ≠ j)
    (b : k ≠ i) (c : k ≠ j) :
    Cyclic.tri (facets F o i) (facets F o j) (facets F o k) ≠ 0 := by
  have ht := no_three (dual hi h hn o ho) a.symm b c
  convert ht using 2
  simp [turn,wedge,Cyclic.tri,Cyclic.det,facets,xy]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem noTriple {K : Type*} [Field K] (a : ι → K × K)
    (ht : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → Cyclic.tri (a i) (a j) (a k) ≠ 0) :
    Jets.NoTriple (fun i => Cyclic.L (a i)) := by
  intro i j k hij hki hkj x hi' hj' hk'
  have hd := ht i j k hij hki hkj
  simp [Cyclic.L] at hi' hj' hk'
  have hx : x 0 = 0 := by
    apply mul_left_cancel₀ hd
    unfold Cyclic.tri Cyclic.det
    linear_combination ((a k).2-(a j).2)*hi' + ((a i).2-(a k).2)*hj' + ((a j).2-(a i).2)*hk'
  have hy : x 1 = 0 := by
    apply mul_left_cancel₀ hd
    unfold Cyclic.tri Cyclic.det
    linear_combination ((a j).1-(a k).1)*hi' + ((a k).1-(a i).1)*hj' + ((a i).1-(a j).1)*hk'
  simp [hx,hy] at hi'
  funext l
  fin_cases l <;> simp [hx,hy,hi']

theorem coefficient (ho : o ∈ interior (F).body) (i : ι) :
    Cyclic.lineCoeff σ (facets F o) i ≠ 0 := by
  classical
  apply Cyclic.lineCoeff_ne
  exact general hi h hn o ho (fun e => (h i).1 ((congrArg σ e).symm.trans (σ.apply_symm_apply i)))
    (different h hn i) (h i).1

end RoundTwo.Lines
