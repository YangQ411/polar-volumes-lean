import Results.LiftedCover
noncomputable section
namespace PolarVolumes.Lifted.Cover
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 8000
set_option maxHeartbeats 4000000

open Set Filter
open scoped Topology
variable {E Q ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (A : Cover ι E Q) {α : ℝ}

theorem realize {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : ℝ} (hm : 0 ≤ M) (f : A.Site → F) (hf : ∀ x, ‖f x‖ ≤ M)
    (hd : ∀ x y : A.Site, x.i = y.i → ‖f x-f y‖ ≤ M * dist x.x y.x ^ α) :
    ∃ u : Field (A.weight α) F, ‖u‖ ≤ M ∧ ∀ x, u.val.1 x = f x := by
  have H (x y : A.Site) : ‖A.weight α x y • (f x - f y)‖ ≤ M := by
    unfold weight
    split_ifs with h
    · by_cases he : x.x = y.x
      · have e : x = y := by cases x; cases y; simp_all
        subst y; simpa using hm
      have hp := Real.rpow_pos_of_pos (dist_pos.mpr he) α
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div]
      exact (div_le_iff₀ hp).mpr (hd x y h)
    · simpa using hm
  exact ⟨pack (A.weight α) f M hf H, field_le _ hm hf H, fun _ => rfl⟩

theorem realize_zero {M : ℝ} (hm : 0 ≤ M) (f : A.Site → ℝ) (hf : ∀ x, |f x| ≤ M)
    (hd : ∀ x y : A.Site, x.i = y.i → |f x-f y| ≤ M * dist x.x y.x ^ α)
    (hc : ∀ x y, A.point x = A.point y → f x = f y) :
    ∃ u : A.ZeroSpace α, ‖u‖ ≤ M ∧ ∀ x, u.val.val.1 x = f x := by
  obtain ⟨u,h,e⟩ := A.realize (α:=α) hm f hf hd
  have hp : u ∈ compatible (A.weight α) A.point := by
    intro x y he
    rw [e,e,hc x y he]
  exact ⟨⟨u,hp⟩,h,e⟩

theorem jet_unique {u v : A.TwoSpace α} (h : A.inclusion α u = A.inclusion α v) : u = v := by
  have h0 : u.val.1 = v.val.1 := h
  have h1 : u.val.2.1 = v.val.2.1 := by
    apply field_ext
    rintro ⟨i,x,hx⟩
    have d := (u.property i x hx).1
    rw [h0] at d
    have k := d.unique (v.property i x hx).1
    rw [A.coord_in i x hx] at k
    exact k
  have h2 : u.val.2.2 = v.val.2.2 := by
    apply field_ext
    rintro ⟨i,x,hx⟩
    have d := (u.property i x hx).2
    rw [h1] at d
    have k := d.unique (v.property i x hx).2
    rw [A.coord_in i x hx] at k
    exact k
  exact Subtype.ext (Prod.ext h0 (Prod.ext h1 h2))

#print axioms realize_zero
#print axioms jet_unique
end PolarVolumes.Lifted.Cover
