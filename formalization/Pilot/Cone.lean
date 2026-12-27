import RoundTwo.DBase
import Results.StrictRows
import Mathlib.Data.Int.ModEq

/-! # Integral progressions meet the actual strict row chamber -/

namespace Pilot

open RoundTwo.Gen PolarVolumes.Incidence PolarVolumes.Fields Filter Topology

/-- Common positive scaling preserves both families of strict determinant tests. -/
theorem strict_smul {ι : Type} [Fintype ι] {τ : Equiv.Perm ι} {c : ι → ℝ × ℝ}
    (hc : c ∈ strictRows τ) {r : ℝ} (hr : 0 < r) : r • c ∈ strictRows τ := by
  have step (x y : ℝ × ℝ) (h : 0 < det x y) : 0 < det (r • x) (r • y) := by
    rw [show det (r • x) (r • y) = r ^ 2 * det x y by simp [det]; ring]
    exact mul_pos (sq_pos_of_pos hr) h
  constructor
  · exact fun i => step _ _ (hc.1 i)
  · intro i j hji hjn
    simp only [Pi.smul_apply, ← smul_sub]
    exact step _ _ (hc.2 i j hji hjn)

/-- The integral direction is supplied by the explicit historical witness. -/
theorem integral_direction (k : ℕ) :
    ∃ c : Index k × Bool → ℤ,
      (fun i => ((c (i,false) : ℝ), (c (i,true) : ℝ))) = exampleRows k := by
  have aux (j : ℕ) : ∃ z : ℤ × ℤ, ((z.1 : ℝ), (z.2 : ℝ)) = curve k j := by
    unfold curve
    split
    · exact ⟨(1 - (j : ℤ)^2,j), by simp [arch]⟩
    split
    · exact ⟨(-(3*((k : ℤ)+2)^2),1), by simp [leftEnd,wide]⟩
    · exact ⟨(0,-1), by simp [bottomEnd]⟩
  choose z hz using aux
  exact ⟨fun p => if p.2 then (z p.1.val).2 else (z p.1.val).1,
    funext fun i => hz i.val⟩

/-- Every coordinatewise residue class with positive modulus meets the strict polygon chamber. -/
theorem cone (k a : ℕ) (ha : 1 ≤ a) (b : Index k × Bool → ℤ) :
    ∃ t : Index k × Bool → ℤ, (∀ i, t i ≡ b i [ZMOD a]) ∧
      (fun i => ((t (i,false) : ℝ), (t (i,true) : ℝ))) ∈ strictRows (σ k) := by
  obtain ⟨c, he⟩ := integral_direction k
  let C : Index k → ℝ × ℝ := fun i => ((c (i,false) : ℝ), (c (i,true) : ℝ))
  let B : Index k → ℝ × ℝ := fun i => ((b (i,false) : ℝ), (b (i,true) : ℝ))
  have hc : C ∈ strictRows (σ k) := by
    rw [show C = exampleRows k from he]
    exact strict_nonempty k
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (Nat.lt_of_succ_le ha)
  have ht : Tendsto (fun m : ℕ => (a : ℝ) • C + (m : ℝ)⁻¹ • B) atTop (𝓝 ((a : ℝ) • C)) := by
    simpa using (tendsto_const_nhds (x := (a : ℝ) • C)).add
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.inv_tendsto_atTop |>.smul_const B)
  obtain ⟨m, hm, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually ((strict_open _).eventually_mem (strict_smul hc ha')))).exists
  refine ⟨fun i => b i + a * ((m : ℤ) * c i), fun i =>
    Int.ModEq.symm (Int.modEq_iff_add_fac.mpr ⟨(m : ℤ) * c i, rfl⟩), ?_⟩
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h' := strict_smul h hm'
  rw [smul_add, smul_inv_smul₀ hm'.ne'] at h'
  convert h' using 1
  ext i <;> simp [B,C] <;> ring

end Pilot
