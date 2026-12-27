import Results.Dominance

open PolarVolumes.Fields Set
namespace PolarVolumes.Incidence
noncomputable section
variable {ι : Type} [Fintype ι]

def strictRows (σ : Equiv.Perm ι) : Set (ι → ℝ × ℝ) :=
  {a | (∀ i, 0 < det (a i) (a (σ i))) ∧
    ∀ i j, j ≠ i → j ≠ σ i → 0 < det (a (σ i) - a i) (a j - a i)}

theorem strict_open (σ : Equiv.Perm ι) : IsOpen (strictRows σ) := by
  simp only [strictRows,ofPred_and,ofPred_forall]
  apply IsOpen.inter
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    unfold det
    fun_prop
  · apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro _
    apply isOpen_iInter_of_finite
    intro _
    apply isOpen_lt continuous_const
    unfold det
    fun_prop

def wide (n : ℕ) : ℝ := 3*((n:ℝ)+2)^2
def arch (i : ℕ) : ℝ × ℝ := (1-(i:ℝ)^2,i)
def leftEnd (n : ℕ) : ℝ × ℝ := (-wide n,1)
def bottomEnd : ℝ × ℝ := (0,-1)
def curve (n j : ℕ) := if j ≤ n then arch j else if j = n+1 then leftEnd n else bottomEnd
def exampleRows (n : ℕ) (j : Fin (n+3)) := curve n j.val

lemma wide_pos (n : ℕ) : 0 < wide n := by unfold wide; positivity
lemma arch_step (i : ℕ) : 0 < det (arch i) (arch (i+1)) := by
  simp [det,arch]
  nlinarith

lemma third_arch (i j : ℕ) (h : j ≠ i) (k : j ≠ i+1) :
    0 < det (arch (i+1) - arch i) (arch j - arch i) := by
  have e : det (arch (i+1) - arch i) (arch j - arch i) =
      ((j:ℝ)-i)*(j-i-1) := by simp [det,arch]; ring
  rw [e]
  rcases (show j < i ∨ i+1 < j by omega) with h'|h'
  · have : (j:ℝ) < i := by exact_mod_cast h'
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have : (i:ℝ)+1 < j := by exact_mod_cast h'
    exact mul_pos (by linarith) (by linarith)

lemma step_third (n i j : ℕ) (hi : i < n) (h : j ≠ i) (k : j ≠ i+1) :
    0 < det (arch (i+1) - arch i) (curve n j - arch i) := by
  have hin : (i:ℝ) < n := by exact_mod_cast hi
  unfold curve
  split
  · exact third_arch i j h k
  split
  · simp [det,arch,leftEnd,wide]
    nlinarith [sq_nonneg (i:ℝ)]
  · simp [det,arch,bottomEnd]
    nlinarith

lemma lower_side (n i : ℕ) (hi : i ≤ n) :
    0 < det (bottomEnd - leftEnd n) (arch i - leftEnd n) := by
  have e : det (bottomEnd - leftEnd n) (arch i - leftEnd n) =
      wide n*i + wide n + 2 - 2*(i:ℝ)^2 := by simp [det,bottomEnd,leftEnd,arch]; ring
  have hin : (i:ℝ) ≤ n := by exact_mod_cast hi
  have hm := mul_nonneg (wide_pos n).le (Nat.cast_nonneg (α := ℝ) i)
  rw [e]
  unfold wide at *
  nlinarith [sq_le_sq' (by linarith : -(n:ℝ) ≤ i) hin]

lemma upper_side (n i : ℕ) (hi : i < n) :
    0 < det (leftEnd n - arch n) (arch i - arch n) := by
  have e : det (leftEnd n - arch n) (arch i - arch n) =
      ((n:ℝ)-i)*(wide n + 1 - n - i + n*(i:ℝ)) := by simp [det,leftEnd,arch]; ring
  have hin : (i:ℝ) < n := by exact_mod_cast hi
  rw [e]
  apply mul_pos (by linarith)
  unfold wide
  nlinarith [show 0 ≤ (n:ℝ)*i by positivity]

lemma end_turn (n : ℕ) : 0 < det (leftEnd n - arch n) (bottomEnd - arch n) := by
  rw [show det (leftEnd n - arch n) (bottomEnd - arch n) =
    det (bottomEnd - leftEnd n) (arch n - leftEnd n) by simp [det]; ring]
  exact lower_side n n le_rfl

lemma curve_steps (n i : ℕ) (hi : i < n+2) :
    0 < det (curve n i) (curve n (i+1)) ∧
    ∀ j < n+3, j ≠ i → j ≠ i+1 →
      0 < det (curve n (i+1) - curve n i) (curve n j - curve n i) := by
  by_cases h : i < n
  · rw [show curve n i = arch i by simp [curve,h.le],show curve n (i+1) = arch (i+1) by simp [curve,h]]
    exact ⟨arch_step i,fun j _ => step_third n i j h⟩
  by_cases h' : i = n
  · subst i
    rw [show curve n n = arch n by simp [curve],
        show curve n (n+1) = leftEnd n by simp [curve]]
    constructor
    · simp [det,arch,leftEnd]
      have : (n:ℝ) ≤ wide n := by unfold wide; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) n)]
    intro j hj hj' hj''
    by_cases hjn : j < n
    · rw [show curve n j = arch j by simp [curve,hjn.le]]
      exact upper_side n j hjn
    · rw [show curve n j = bottomEnd by simp [curve,show ¬j ≤ n by omega,hj'']]
      exact end_turn n
  have ei : i = n+1 := by omega
  subst i
  rw [show curve n (n+1) = leftEnd n by simp [curve],
      show curve n (n+1+1) = bottomEnd by simp [curve,show ¬n+1+1 ≤ n by omega]]
  refine ⟨by simpa [det,bottomEnd,leftEnd] using wide_pos n,?_⟩
  intro j hj h1 h2
  have hjn : j ≤ n := by omega
  rw [show curve n j = arch j by simp [curve,hjn]]
  exact lower_side n j hjn

lemma curve_last (n : ℕ) :
    0 < det (curve n (n+2)) (curve n 0) ∧
    ∀ j < n+3, j ≠ n+2 → j ≠ 0 →
      0 < det (curve n 0 - curve n (n+2)) (curve n j - curve n (n+2)) := by
  rw [show curve n 0 = arch 0 by simp [curve],
    show curve n (n+2) = bottomEnd by simp [curve,show ¬n+2 ≤ n by omega]]
  refine ⟨by norm_num [det,bottomEnd,arch],?_⟩
  intro j hj h1 h2
  by_cases h : j ≤ n
  · have : (0:ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero h2
    simp [det,curve,h,arch,bottomEnd]
    nlinarith
  · have : j = n+1 := by omega
    subst j
    simp [curve,det,leftEnd,bottomEnd,arch]
    linarith [wide_pos n]

theorem strict_nonempty (n : ℕ) : exampleRows n ∈ strictRows (finRotate (n+3)) := by
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i < n+2
    · rw [finRotate_of_lt h]
      exact (curve_steps n i h).1
    · have e : i = n+2 := by omega
      subst i
      rw [finRotate_last']
      exact (curve_last n).1
  · rintro ⟨i,hi⟩ ⟨j,hj⟩ h1 h2
    by_cases h : i < n+2
    · rw [finRotate_of_lt h] at h2 ⊢
      exact (curve_steps n i h).2 j hj (fun he => h1 (Fin.ext he)) (fun he => h2 (Fin.ext he))
    · have e : i = n+2 := by omega
      subst i
      rw [finRotate_last'] at h2 ⊢
      exact (curve_last n).2 j hj (fun he => h1 (Fin.ext he)) (fun he => h2 (Fin.ext he))

end
end PolarVolumes.Incidence
