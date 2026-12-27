import Results.WeakCoefficients

noncomputable section
namespace PolarVolumes.PolyCore
open Area Gap Set
open scoped ContDiff Matrix

/-- Exact replacement formula. In particular the nonscalar error has
the inverse Hessian as a factor on both sides. -/
theorem sandwich (A H J S : Mat) (δ m a : ℝ)
    (hh : H = δ • A - m • J.adjugate) (hm : m = δ * A.det) :
    let B := δ • (a • J - S)
    a • H + m • S.adjugate = (a*δ - (A*B).trace) • A + A * B * A := by
  intro B
  subst H m
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B,Matrix.adjugate_fin_two,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.det_fin_two] <;> ring

variable {K : Set Plane}
def Reg (K : Set Plane) (A : Plane → Mat) :=
  ∀ y ∈ K, ∀ i j, ContDiffAt ℝ ∞ (fun q => A q i j) y

lemma bound_matrix (hk : IsCompact K) {A : Plane → Mat} (h : Reg K A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ K, ∀ i j, |A y i j| ≤ C := by
  choose c hc using fun i j => hk.exists_bound_of_continuousOn (f:=fun y => A y i j)
    (fun y hy => (h y hy i j).continuousAt.continuousWithinAt)
  let d := ∑ i, ∑ j, |c i j|
  refine ⟨max 1 d,le_max_left _ _,fun y hy i j => ?_⟩
  have hh : |A y i j| ≤ c i j := by simpa [Real.norm_eq_abs] using hc i j y hy
  apply ((hh.trans (le_abs_self _)).trans _).trans (le_max_right _ d)
  exact (Finset.single_le_sum (f:=fun k => |c i k|) (fun k _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun l => ∑ k, |c l k|)
      (fun l _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

lemma reg_tr {A B : Plane → Mat} (hA : Reg K A) (hB : Reg K B)
    {y : Plane} (hy : y ∈ K) : ContDiffAt ℝ ∞ (fun q => (A q * B q).trace) y := by
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  exact (((hA y hy 0 0).mul (hB y hy 0 0)).add ((hA y hy 0 1).mul (hB y hy 1 0))).add
    (((hA y hy 1 0).mul (hB y hy 0 1)).add ((hA y hy 1 1).mul (hB y hy 1 1)))

lemma bound_tr {A B : Mat} {C e : ℝ} (hA : ∀ i j, |A i j| ≤ C)
    (hB : ∀ i j, |B i j| ≤ e) : |(A * B).trace| ≤ 4*C*e := by
  have h (i j) : |A i j * B j i| ≤ C*e := by
    rw [abs_mul]
    exact mul_le_mul (hA i j) (hB j i) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))
  simp only [Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add (h 0 0) (h 0 1)))
    ((abs_add_le _ _).trans (add_le_add (h 1 0) (h 1 1)))).trans
  exact le_of_eq (by ring)

lemma scaled_approx (hk : IsCompact K) {δ : Plane → ℝ}
    (hd : ContinuousOn δ K) (f : Plane → ℝ) (hf : ContinuousOn f K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a : poly, ∀ y ∈ K, |δ y * (f y - a.val y)| ≤ ε := by
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hd
  let c := max 1 M
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨a,ha⟩ := uniform_approx hk f hf (div_pos he hc)
  refine ⟨a,fun y hy => ?_⟩
  rw [abs_mul,abs_sub_comm]
  have hu : |δ y| ≤ c := by simpa only [Real.norm_eq_abs] using (hM y hy).trans (le_max_right 1 M)
  exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left (ha y hy).le hc.le).trans_eq (mul_div_cancel₀ _ hc.ne'))

lemma make_poly {H S : Plane → Mat} {m : Plane → ℝ} (a : poly)
    (hh : ∀ i j, (fun y => H y i j) ∈ poly) (hm : m ∈ poly)
    (hs : ∀ i j, (fun y => S y i j) ∈ poly) :
    ∃ d : I → I → poly, ∀ y i j,
      (d i j).val y = (a.val y • H y + m y • (S y).adjugate) i j := by
  have adj (i j : I) : (fun y => (S y).adjugate i j) ∈ poly := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;>
      first | exact hs _ _ | exact poly.neg_mem (hs _ _)
  exact ⟨fun i j => ⟨_,poly.add_mem (poly.mul_mem a.property (hh i j)) (poly.mul_mem hm (adj i j))⟩,
    fun _ _ _ => rfl⟩

#print axioms sandwich
#print axioms make_poly
end PolarVolumes.PolyCore
