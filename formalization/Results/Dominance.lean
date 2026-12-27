import Results.RealBranch
import Results.CoordinateRing
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

open PolarVolumes.Fields MvPolynomial Set
namespace PolarVolumes.Incidence
noncomputable section

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem compact_by_three (a : ι → ℝ × ℝ) (i j k : ι)
    (hab : 0 < det (a i) (a j)) (hbc : 0 < det (a j) (a k))
    (hca : 0 < det (a k) (a i)) :
    IsCompact {x | ∀ l, 0 ≤ 1 - paired (a l) x} := by
  let A := det (a j) (a k)
  let B := det (a k) (a i)
  let C := det (a i) (a j)
  let M := A+B+C
  let back : ℝ × ℝ → ℝ × ℝ := fun u =>
    (((1-u.1)*(a j).2 - (1-u.2)*(a i).2)/C,
      ((1-u.2)*(a i).1 - (1-u.1)*(a j).1)/C)
  have cont : Continuous back := by unfold back; fun_prop
  refine (isCompact_Icc (a := ((0,0) : ℝ × ℝ)) (b := (M/A,M/B))).image cont
    |>.of_isClosed_subset ?_ ?_
  · simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le continuous_const
      (show Continuous (fun x => 1 - paired (a l) x) by unfold paired; fun_prop)
  · intro x hx
    have rel : A*(1 - paired (a i) x) + B*(1 - paired (a j) x) +
        C*(1 - paired (a k) x) = M := by
      unfold M A B C det paired
      ring
    have hi := mul_nonneg hbc.le (hx i)
    have hj := mul_nonneg hca.le (hx j)
    have hk := mul_nonneg hab.le (hx k)
    refine ⟨(1-paired (a i) x,1-paired (a j) x),⟨⟨hx i,hx j⟩,?_,?_⟩,?_⟩
    · apply (le_div_iff₀ hbc).mpr
      change (1 - paired (a i) x) * A ≤ M
      change 0 ≤ B * _ at hj
      change 0 ≤ C * _ at hk
      linarith
    · apply (le_div_iff₀ hca).mpr
      change (1 - paired (a j) x) * B ≤ M
      change 0 ≤ A * _ at hi
      change 0 ≤ C * _ at hk
      linarith
    · apply Prod.ext <;> dsimp only [back] <;> apply (div_eq_iff hab.ne').mpr <;>
        unfold det paired <;> ring

def row (n i : ℕ) : ℝ × ℝ :=
  if i ≤ n then (1,i) else if i = n+1 then (-1,1) else (0,-1)

def sample (n : ℕ) (i : Fin (n+3)) := row n i.val

lemma row_det (n i : ℕ) (hi : i < n+2) :
    0 < det (row n i) (row n (i+1)) := by
  by_cases h : i < n
  · simp [row,h.le,show i+1 ≤ n by omega,det]
  by_cases h' : i = n
  · subst i
    simp [row,det]
    positivity
  have he : i = n+1 := by omega
  subst i
  simp [row,det,show ¬ n+1+1 ≤ n by omega]

theorem sample_det (n : ℕ) (i : Fin (n+3)) :
    0 < det (sample n i) (sample n (finRotate _ i)) := by
  obtain ⟨i, hi⟩ := i
  by_cases h : i < n+2
  · rw [finRotate_of_lt h]
    exact row_det n i h
  · have e : i = n+2 := by omega
    subst i
    rw [finRotate_last']
    simp [sample,row,det,show ¬ n+2 ≤ n by omega]

def unpack (u : ι × Bool → ℝ) (i : ι) := (u (i,false),u (i,true))

def facetBox (n : ℕ) : Set (Fin (n+3) × Bool → ℝ) :=
  {u | (∀ i, 0 < det (unpack u i) (unpack u (finRotate _ i))) ∧
    0 < det (unpack u 0) (unpack u ⟨n+1,by omega⟩) ∧
    0 < det (unpack u ⟨n+1,by omega⟩) (unpack u ⟨n+2,by omega⟩) ∧
    0 < det (unpack u ⟨n+2,by omega⟩) (unpack u 0)}

theorem facetBox_open (n : ℕ) : IsOpen (facetBox n) := by
  have op (i j : Fin (n+3)) :
      IsOpen {u | 0 < det (unpack u i) (unpack u j)} := by
    exact isOpen_lt continuous_const
      (show Continuous (fun u => det (unpack u i) (unpack u j)) by unfold unpack det; fun_prop)
  simp only [facetBox,ofPred_and,ofPred_forall]
  exact (isOpen_iInter_of_finite fun i => op i _).inter
    ((op _ _).inter ((op _ _).inter (op _ _)))

theorem facetBox_nonempty (n : ℕ) : (facetBox n).Nonempty := by
  let v := fun j : Fin (n+3) × Bool => if j.2 then (sample n j.1).2 else (sample n j.1).1
  have e : unpack v = sample n := by funext i; rfl
  refine ⟨v,?_⟩
  simp only [facetBox,mem_ofPred_eq,e]
  refine ⟨sample_det n,?_,?_,?_⟩ <;>
    simp [sample,row,det,show ¬ n+2 ≤ n by omega]

theorem facetBox_compact (n : ℕ) {u} (h : u ∈ facetBox n) :
    IsCompact {x | ∀ i, 0 ≤ 1 - paired (unpack u i) x} :=
  compact_by_three _ 0 ⟨n+1,by omega⟩ ⟨n+2,by omega⟩ h.2.1 h.2.2.1 h.2.2.2

theorem polynomial_identity (n : ℕ) (p : MvPolynomial (Fin (n+3) × Bool) ℚ)
    (hp : ∀ u ∈ facetBox n, aeval u p = 0) : p = 0 := by
  obtain ⟨x,hx⟩ := facetBox_nonempty n
  have hn := (facetBox_open n).mem_nhds hx
  rw [nhds_pi, Filter.mem_pi] at hn
  obtain ⟨I,_,t,ht,hsub⟩ := hn
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [map_zero]
  apply MvPolynomial.funext_set t (fun i => infinite_of_mem_nhds _ (ht i))
  intro u hu
  rw [map_zero,eval_map]
  exact hp u (hsub fun i _ => hu i (mem_univ _))

variable (σ : Equiv.Perm ι)

def genericPt :=
  criticalPoints σ ℚ (Coord σ ℚ) (AlgHom.id ℚ _)

def projection : Poly ℚ ι →ₐ[ℚ] Coord σ ℚ :=
  tupleEval ℚ (genericPt σ).val.1

theorem base_change {R : Type} [CommRing R] [Algebra ℚ R]
    (a : ι → R × R) (x : R × R) (h : critical σ a x) :
    ((criticalPoints σ ℚ R).symm ⟨(a,x),h⟩).comp (projection σ) = tupleEval ℚ a := by
  let g := (criticalPoints σ ℚ R).symm ⟨(a,x),h⟩
  have e := natural σ g (genericPt σ).val.1 (genericPt σ).val.2 (genericPt σ).property
  have hi : (criticalPoints σ ℚ (Coord σ ℚ)).symm (genericPt σ) = AlgHom.id ℚ _ :=
    (criticalPoints σ ℚ (Coord σ ℚ)).symm_apply_apply _
  rw [show (⟨((genericPt σ).val.1, (genericPt σ).val.2), (genericPt σ).property⟩ :
    {z : (ι → Coord σ ℚ × Coord σ ℚ) × Coord σ ℚ × Coord σ ℚ //
      critical σ z.1 z.2}) = genericPt σ from rfl, hi] at e
  have he : mapPair g ∘ (genericPt σ).val.1 = a := by
    have heq := (criticalPoints σ ℚ R).symm.injective
      (show _ = (criticalPoints σ ℚ R).symm ⟨(a,x),h⟩ from e)
    exact congrArg (fun z => z.val.1) heq
  change g.comp (projection σ) = _
  ext ⟨i,b⟩
  have h0 := congrFun he i
  cases b
  · simpa [projection, tupleEval,mapPair] using congrArg Prod.fst h0
  · simpa [projection, tupleEval,mapPair] using congrArg Prod.snd h0

theorem dense_from_lifts (n : ℕ)
    (h : ∀ u ∈ facetBox n, ∃ x, critical (finRotate (n+3)) (unpack u) x) :
    Function.Injective (projection (finRotate (n+3))) := by
  intro p q hp
  apply sub_eq_zero.mp
  apply polynomial_identity n
  intro u hu
  obtain ⟨x,hx⟩ := h u hu
  have eq : (aeval u : Poly ℚ _ →ₐ[ℚ] ℝ) = tupleEval ℚ (unpack u) := by
    ext ⟨i,b⟩
    cases b <;> simp [tupleEval,unpack]
  rw [eq, ← base_change _ _ _ hx,AlgHom.comp_apply,map_sub,hp,sub_self,map_zero]

theorem incidenceDominance (n : ℕ) :
    Function.Injective (projection (finRotate (n+3))) := by
  apply dense_from_lifts
  intro u hu
  exact exists_critical _ _ hu.1 (facetBox_compact n hu)

end
end PolarVolumes.Incidence
