import Results.InterpolationResidual

noncomputable section
namespace PolarVolumes.Residual
open Set Matrix Filter Topology

variable {ι n X : Type} [Fintype ι] [Fintype n] [DecidableEq ι] [DecidableEq n]
  [TopologicalSpace X] (N : Matrix ι n ℝ) {l : X → ι → ℝ} {K : Set X}

/-- Only rows indexed by vanishing labels must be linearly independent. -/
def active (l₀ : ι → ℝ) := LinearIndependent ℝ (fun i : {i // l₀ i = 0} => N.row i.val)

omit [Fintype ι] [DecidableEq ι] [DecidableEq n] in
theorem interpolate (l₀ : ι → ℝ) (ha : active N l₀) (v : ι → ℝ) :
    ∃ w : n → ℝ, ∀ i, l₀ i = 0 → (N *ᵥ w) i = v i := by
  let A : Matrix {i // l₀ i = 0} n ℝ := Matrix.of (fun i j => N i.val j)
  have hi : LinearIndependent ℝ A.row := ha
  obtain ⟨w,hw⟩ := hi.mulVec_surjective (fun i => v i.val)
  exact ⟨w,fun i h => congrFun hw ⟨i,h⟩⟩

omit [DecidableEq ι] [DecidableEq n] in
theorem comparison_continuous (hl : ContinuousOn l K)
    {x : X} (hx : x ∈ K) (v : ι → ℝ) (w : n → ℝ)
    (hw : ∀ i, l x i = 0 → (N *ᵥ w) i = v i) :
    ContinuousWithinAt (fun z => energy N (l z) v w) K x := by
  unfold ContinuousWithinAt energy
  refine tendsto_finsetSum _ fun i _ => ?_
  by_cases he : l x i = 0
  · simp only [hw i he, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div]
    exact tendsto_const_nhds
  · have h := (continuous_apply i).continuousAt.tendsto.comp (hl x hx)
    exact tendsto_const_nhds.div h he

omit [DecidableEq ι] [DecidableEq n] in
/-- A finite patch argument bounds the energy of suitable interpolants.
The conclusion concerns all points of K, using totalized division at zero.
Only strictly positive labels are used in the minimization step. -/
theorem interpolation_bound (hk : IsCompact K) (hl : ContinuousOn l K)
    (ha : ∀ x ∈ K, active N (l x)) (v : ι → ℝ) :
    ∃ C : ℝ, ∀ x ∈ K, ∃ w : n → ℝ, energy N (l x) v w ≤ C := by
  refine hk.induction_on (p := fun U => ∃ C : ℝ, ∀ x ∈ U, ∃ w : n → ℝ,
    energy N (l x) v w ≤ C) ⟨0,by simp⟩ ?_ ?_ ?_
  · rintro U V huv ⟨c,h⟩
    exact ⟨c,fun x hx => h x (huv hx)⟩
  · rintro U V ⟨a,h⟩ ⟨b,g⟩
    refine ⟨max a b,?_⟩
    rintro x (hx|hx)
    · obtain ⟨w,hw⟩ := h x hx
      exact ⟨w,hw.trans (le_max_left _ _)⟩
    · obtain ⟨w,hw⟩ := g x hx
      exact ⟨w,hw.trans (le_max_right _ _)⟩
  · intro x hx
    obtain ⟨w,hw⟩ := interpolate N (l x) (ha x hx) v
    let C := energy N (l x) v w + 1
    have hc : energy N (l x) v w < C := lt_add_one _
    have he := (comparison_continuous N hl hx v w hw).tendsto.eventually (gt_mem_nhds hc)
    exact ⟨{z | energy N (l z) v w < C},he,C,fun z hz => ⟨w,le_of_lt hz⟩⟩

theorem uniform_entries (hk : IsCompact K) (hl : ContinuousOn l K)
    (ha : ∀ x ∈ K, active N (l x)) (hN : Function.Injective N.mulVec) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, (∀ i, 0 < l x i) → ∀ i j, |R N (l x) i j| ≤ C := by
  choose c hc using fun i : ι => interpolation_bound N hk hl ha (Pi.single i 1)
  obtain ⟨B,hB⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 B,lt_max_of_lt_left one_pos,?_⟩
  intro x hx hp i j
  obtain ⟨w,hw⟩ := hc i x hx
  obtain ⟨z,hz⟩ := hc j x hx
  refine (entry_bound N (l x) hN hp i j w z).trans (le_trans ?_ (le_max_right 1 B))
  have hi : c i ≤ B := hB (mem_range_self i)
  have hj : c j ≤ B := hB (mem_range_self j)
  linarith

omit [DecidableEq ι] [DecidableEq n] [Fintype n] in
theorem norm_bound {A : Matrix ι ι ℝ} {C : ℝ} (hc : 0 < C) (hh : ∀ i j, |A i j| ≤ C)
    (v : ι → ℝ) :
    v ⬝ᵥ (A *ᵥ v) ≤ (C * Fintype.card ι) * ∑ i, (v i)^2 := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, C * (v i ^ 2 + v j ^ 2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      have h := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hh i j) (abs_nonneg (v j))) (abs_nonneg (v i))
      refine h.trans ?_
      have h' := mul_le_mul_of_nonneg_left
        (show 2 * |v i| * |v j| ≤ v i ^ 2 + v j ^ 2 by
          nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]) hc.le
      linarith
    _ = _ := by
      simp only [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem uniform_energy (hk : IsCompact K) (hl : ContinuousOn l K)
    (ha : ∀ x ∈ K, active N (l x)) (hN : Function.Injective N.mulVec) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, (∀ i, 0 < l x i) → ∀ v,
      0 ≤ v ⬝ᵥ (R N (l x) *ᵥ v) ∧ v ⬝ᵥ (R N (l x) *ᵥ v) ≤ C * ∑ i, (v i)^2 := by
  obtain ⟨C,hC,h⟩ := uniform_entries N hk hl ha hN
  refine ⟨C * Fintype.card ι,by positivity,?_⟩
  intro x hx hp v
  refine ⟨?_,norm_bound hC (h x hx hp) v⟩
  rw [← (minimum N (l x) hN hp v).1, ← pairing_energy]
  exact pairing_nonneg _ hp _

/-- Recover a uniformly bounded matrix of scaled inverse-Hessian columns
by applying the left inverse from one fixed Gram matrix. -/
theorem uniform_columns (hk : IsCompact K) (hl : ContinuousOn l K)
    (ha : ∀ x ∈ K, active N (l x)) (hN : Function.Injective N.mulVec) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, (∀ i, 0 < l x i) → ∀ k i,
      |((M N (l x))⁻¹ * Nᵀ) k i / l x i| ≤ C := by
  let B := fit N (fun _ => 1)
  have he : B * N = 1 := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp
      (gram_pos N (fun _ => 1) hN (fun _ => one_pos)).isUnit
    unfold B fit
    rw [Matrix.mul_assoc, ← M, Matrix.nonsing_inv_mul _ hu]
  obtain ⟨P,hP⟩ := (Set.finite_range (fun p : n × ι => |B p.1 p.2|)).bddAbove
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hl
  obtain ⟨C,hC,h⟩ := uniform_entries N hk hl ha hN
  refine ⟨(Fintype.card ι : ℝ) * (|P| * (1 + |D| * C)),by positivity,?_⟩
  intro x hx hp k i
  have hd : diagonal (l x) * W (l x) = 1 := by
    rw [W, diagonal_mul_diagonal]
    simp [fun i => (hp i).ne']
  have hfit : fit N (l x) = B * (1 - diagonal (l x) * R N (l x)) := by
    rw [R, Matrix.mul_sub (diagonal (l x)), ← Matrix.mul_assoc (diagonal (l x)), hd, Matrix.one_mul, sub_sub_cancel,
      ← Matrix.mul_assoc, he, Matrix.one_mul]
  rw [← fit_entry, hfit, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ _j : ι, |P| * (1 + |D| * C)) _ (by simp)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, Matrix.sub_apply, Matrix.diagonal_mul]
  have hb : |B k j| ≤ P := hP (mem_range_self (k,j))
  refine mul_le_mul (hb.trans (le_abs_self P)) ?_ (abs_nonneg _) (abs_nonneg _)
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · simp [Matrix.one_apply]
    split <;> norm_num
  · have hz : |l x j| ≤ |D| := (norm_le_pi_norm (l x) j).trans ((hD x hx).trans (le_abs_self _))
    rw [abs_mul]
    exact mul_le_mul hz (h x hx hp j i) (abs_nonneg _) (abs_nonneg _)

#print axioms interpolate
#print axioms comparison_continuous
#print axioms interpolation_bound
#print axioms uniform_entries
#print axioms norm_bound
#print axioms uniform_energy
#print axioms uniform_columns

end PolarVolumes.Residual

