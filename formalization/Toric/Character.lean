import Extremal.Coord
import RoundTwo.Transfer

noncomputable section
open P3A P2B Geo Extremal Matrix IntermediateField
open scoped Matrix
namespace Toric

/-- The integral dual in the given coordinates of the effective torus. -/
def regular (C : Set P6.Dual) (m : Z 3) : Prop := dual (ivec m) ∈ C

def weight (b : E 3) (m : Z 3) : ℝ := b ⬝ᵥ ivec m

theorem affine_field (x : ℝ) (d c : ℕ) (hd : 0 < d) :
    ℚ⟮(d : ℝ) * (x + c)⟯ = ℚ⟮x⟯ := by
  have e := (RoundTwo.Transfer.rescale x (d : ℚ) (by positivity)).1
  simp only [map_natCast] at e
  rw [e, mul_add]
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (IntermediateField.add_mem _
      (mem_adjoin_simple_self _ _) (IntermediateField.mul_mem _ (IntermediateField.natCast_mem _ _) (IntermediateField.natCast_mem _ _)))
  · apply adjoin_simple_le_iff.mpr
    let F := ℚ⟮(d:ℝ)*x + (d:ℝ)*c⟯
    have g := F.sub_mem (mem_adjoin_simple_self ℚ ((d:ℝ)*x + (d:ℝ)*c))
      (F.mul_mem (IntermediateField.natCast_mem F d) (IntermediateField.natCast_mem F c))
    rwa [add_sub_cancel_right] at g

theorem integral_multiple (q : Fin 3 → ℚ) :
    ∃ (d : ℕ) (m : Z 3), 0 < d ∧ ∀ j, (m j : ℝ) = (d:ℝ) * (q j : ℝ) := by
  let d := ∏ j, (q j).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (q i).den_pos
  have aux (j : Fin 3) : ∃ m : ℤ, (m : ℝ) = (d:ℝ) * (q j : ℝ) := by
    have dv : (q j).den ∣ d :=
      Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ j)
    obtain ⟨k,hk⟩ := dv
    refine ⟨(k:ℤ) * (q j).num,?_⟩
    have eq : ((q j).den : ℚ) * q j = (q j).num := by
      rw [mul_comm, Rat.mul_den_eq_num]
    have e : ((q j).den : ℝ) * (q j : ℝ) = (q j).num := by exact_mod_cast eq
    rw [hk,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← e]
    ring
  choose m hm using aux
  exact ⟨d,m,hd,hm⟩

set_option maxHeartbeats 2400000

theorem lift_slope {L : P6.Dual} (a : SliceFrame L) (b : E 3)
    (W : Finset (Z 3)) (hn : W.Nonempty) (hb : L b = 3)
    (hw : ∀ u ∈ W, L (ivec u) = 1) (t : ℕ) :
    ∃ m : Z 3, m ≠ 0 ∧ regular {w | Geo.positive W w} m ∧
      ℚ⟮weight b m⟯ = ℚ⟮((3:ℝ)⁻¹ • a.pt b) 1 - t * ((3:ℝ)⁻¹ • a.pt b) 0⟯ := by
  let bad (u : Z 3) := (t:ℝ) * a.comp (ivec u) 0 - a.comp (ivec u) 1
  obtain ⟨M,hM⟩ := (W.finite_toSet.image bad).bddAbove
  obtain ⟨c,hc⟩ := exists_nat_gt M
  let q : Fin 3 → ℚ := fun i => a.Q⁻¹ i 1 - t * a.Q⁻¹ i 0 + c * a.Q⁻¹ i 2
  obtain ⟨d,m,hd,hm⟩ := integral_multiple q
  have formula (u : E 3) :
      weight u m = d * (a.comp u 1 - t * a.comp u 0 + c * L u) := by
    rw [← a.charge]
    simp only [SliceFrame.comp,a.invQ]
    have entry (i j : Fin 3) : liftQ (a.Q⁻¹) i j = (a.Q⁻¹ i j : ℝ) := rfl
    simp only [weight,ivec,hm,vecMul,dotProduct,
      Fin.sum_univ_succ,q,entry]
    push_cast
    ring
  have pos (u : Z 3) (hu : u ∈ W) : 0 < weight (ivec u) m := by
    rw [formula, hw u hu, mul_one]
    apply mul_pos (by positivity)
    have hh : bad u < c := lt_of_le_of_lt (hM (Set.mem_image_of_mem bad hu)) hc
    unfold bad at hh
    linarith
  refine ⟨m,?_,fun u hu => (pos u hu).le,?_⟩
  · obtain ⟨u,hu⟩ := hn
    have h := pos u hu
    rintro rfl
    simp [weight,ivec,dotProduct] at h
  · rw [formula,hb]
    let x := ((3:ℝ)⁻¹ • a.pt b) 1 - t * ((3:ℝ)⁻¹ • a.pt b) 0
    have eq : (d:ℝ) * (a.comp b 1 - t * a.comp b 0 + c * 3) =
        ((3*d:ℕ):ℝ) * (x + c) := by
      simp [x, SliceFrame.pt]
      ring
    rw [eq]
    exact affine_field x (3*d) c (by positivity)

end Toric
