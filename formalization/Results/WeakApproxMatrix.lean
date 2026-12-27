import Results.WeakSandwich

noncomputable section
namespace PolarVolumes.PolyCore
open Area Gap Set
open scoped ContDiff Matrix
variable {K : Set Plane} {A H J : Plane → Mat} {m δ : Plane → ℝ}

lemma symmetric_approx (hk : IsCompact K) (hd : ContinuousOn δ K)
    (hJ : Reg K J) (hs : ∀ y ∈ interior K, ∀ i j, J y i j = J y j i)
    (a : poly) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Plane → Mat, (∀ i j, (fun y => S y i j) ∈ poly) ∧
      (∀ y i j, S y i j = S y j i) ∧
      ∀ y ∈ interior K, ∀ i j, |δ y * (a.val y * J y i j - S y i j)| ≤ ε := by
  choose g h using fun i j => scaled_approx hk hd (fun y => a.val y * J y i j)
    ((smooth a).continuous.continuousOn.mul
      (fun y hy => (hJ y hy i j).continuousAt.continuousWithinAt)) he
  let S := fun y => Matrix.of fun (i j : I) => (g (min i j) (max i j)).val y
  refine ⟨S,fun i j => (g (min i j) (max i j)).property,?_,?_⟩
  · intro y i j
    simp only [S,Matrix.of_apply,min_comm i j,max_comm i j]
  intro y hy i j
  simp only [S,Matrix.of_apply]
  rcases le_total i j with hij | hij
  · rw [min_eq_left hij,max_eq_right hij]
    exact h i j y (interior_subset hy)
  · rw [min_eq_right hij,max_eq_left hij,hs y hy i j]
    exact h j i y (interior_subset hy)

set_option maxHeartbeats 1400000 in
theorem approximate_matrix (hk : IsCompact K)
    (hA : Reg K A) (hJ : Reg K J) (hs : ∀ y ∈ interior K, ∀ i j, J y i j = J y j i)
    (hd : ∀ y ∈ K, ContDiffAt ℝ ∞ δ y) (hp : ∀ y ∈ K, 0 < δ y)
    (hh : ∀ i j, (fun y => H y i j) ∈ poly) (hm : m ∈ poly)
    (hid : ∀ y ∈ interior K, H y = δ y • A y - m y • (J y).adjugate ∧ m y = δ y * (A y).det)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (d : I → I → poly) (σ : Plane → ℝ) (B : Plane → Mat),
      (∀ y ∈ K, ContDiffAt ℝ ∞ σ y) ∧ Reg K B ∧
      (∀ y ∈ interior K, ∀ i j, B y i j = B y j i) ∧
      (∀ y ∈ interior K, ∀ i j, (d i j).val y = (σ y • A y + A y * B y * A y) i j) ∧
      (∀ y ∈ interior K, ∀ i j, |B y i j| ≤ ε) ∧
      ∀ y ∈ interior K, |σ y-1| ≤ ε := by
  obtain ⟨C,hC,hAc⟩ := bound_matrix hk hA
  have cp : 0 < C := zero_lt_one.trans_le hC
  have cd : ContinuousOn δ K := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  obtain ⟨a,ha⟩ := scaled_approx hk cd (fun y => (δ y)⁻¹)
    (cd.inv₀ (fun y hy => (hp y hy).ne')) (half_pos he)
  let η := ε/(8*C)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨S,hS,hss,hsc⟩ := symmetric_approx hk cd hJ hs a hη
  let B := fun y => δ y • (a.val y • J y - S y)
  let σ := fun y => a.val y * δ y - (A y * B y).trace
  obtain ⟨d,hde⟩ := make_poly a hh hm hS
  have rb : Reg K B := by
    intro y hy i j
    exact (hd y hy).mul (((smooth a).contDiffAt.mul (hJ y hy i j)).sub
      (smooth ⟨_,hS i j⟩).contDiffAt)
  refine ⟨d,σ,B,fun y hy => ((smooth a).contDiffAt.mul (hd y hy)).sub (reg_tr hA rb hy),
    rb,?_,?_,?_,?_⟩
  · intro y hy i j
    simp only [B,Matrix.smul_apply,Matrix.sub_apply,hs y hy i j,hss y i j]
  · intro y hy i j
    rw [hde]
    exact congrArg (fun M : Mat => M i j) (sandwich _ _ _ _ _ _ _ (hid y hy).1 (hid y hy).2)
  · intro y hy i j
    have hu : η ≤ ε := by
      rw [show η = ε/(8*C) from rfl,div_le_iff₀ (by positivity : 0 < 8*C)]
      nlinarith
    exact (hsc y hy i j).trans hu
  · intro y hy
    have hq := interior_subset hy
    have hc := ha y hq
    rw [mul_sub,mul_inv_cancel₀ (hp y hq).ne',mul_comm (δ y),abs_sub_comm] at hc
    have ht := bound_tr (B:=B y) (hAc y hq) (e:=η) (hsc y hy)
    change |a.val y * δ y - (A y * B y).trace - 1| ≤ ε
    rw [sub_right_comm]
    refine (abs_sub _ _).trans ((add_le_add hc ht).trans ?_)
    unfold η
    exact le_of_eq (by field_simp; ring)

#print axioms approximate_matrix
end PolarVolumes.PolyCore
