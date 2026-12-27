import Toric.Character
import Toric.Slope
import Toric.Reeb

noncomputable section
open P3A P2B Geo Extremal RoundFour IntermediateField
namespace Toric

variable {k : ℕ} {b : E 3} {v : ℝ} {C : Set P6.Dual}

theorem weight_mem (b : E 3) (m : Z 3) : weight b m ∈ reebField b := by
  unfold weight dotProduct
  apply (reebField b).sum_mem
  intro i _
  exact (reebField b).mul_mem (coord_mem b i) ((reebField b).intCast_mem (m i))

theorem Competitor.weight_bound (h : Competitor k b v C) (m : Z 3)
    (hn : m ≠ 0) (hr : regular C m) :
    0 < weight b m ∧ IsAlgebraic ℚ (weight b m) ∧ ℚ⟮weight b m⟯ ≤ reebField b ∧
    Module.finrank ℚ ℚ⟮weight b m⟯ ≤ Module.finrank ℚ (reebField b) ∧
    Module.finrank ℚ ℚ⟮weight b m⟯ ≤ 2*k^2+k+1 := by
  have hf := h.bound.1
  have he : ℚ⟮weight b m⟯ ≤ reebField b := adjoin_simple_le_iff.mpr (weight_mem b m)
  have hd := IntermediateField.finrank_le_of_le_right he
  refine ⟨h.positive _ hr ?_, isAlg_of_mem hf (weight_mem b m),he,hd,hd.trans h.bound.2.2.2.2.1⟩
  intro eq
  apply hn
  funext i
  have hh := congrFun (congrArg coords eq) i
  rw [coords_dual] at hh
  change (m i : ℝ) = (0:ℝ) at hh
  exact Int.cast_eq_zero.mp hh

theorem Competitor.generator (h : Competitor k b v C) :
    ∃ m : Z 3, m ≠ 0 ∧ regular C m ∧ ℚ⟮weight b m⟯ = reebField b := by
  obtain ⟨W,L,a,e,hn,hb,hw,hf⟩ := h.frame
  let z := (3:ℝ)⁻¹ • a.pt b
  obtain ⟨s,hs,ht⟩ := goodSlopes (z 0) (z 1) (reebField b) hf h.bound.1
    (2*k^2+k+1) 1 h.bound.2.2.2.2.1
  obtain ⟨t,hm⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  obtain ⟨m,h0,hr,he⟩ := lift_slope a b W hn hb hw t
  exact ⟨m,h0,by rwa [e],he.trans (ht t hm).2.2⟩

def weightDegrees (k : ℕ) : Set ℕ :=
  {r | ∃ b v C, Competitor k b v C ∧ ∃ m : Z 3, m ≠ 0 ∧ regular C m ∧
    Module.finrank ℚ ℚ⟮weight b m⟯ = r}

theorem weight_maximum (k : ℕ) :
    (∀ b v C, Competitor k b v C → ∀ m : Z 3, m ≠ 0 → regular C m →
      0 < weight b m ∧ IsAlgebraic ℚ (weight b m) ∧ ℚ⟮weight b m⟯ ≤ reebField b ∧
      Module.finrank ℚ ℚ⟮weight b m⟯ ≤ Module.finrank ℚ (reebField b) ∧
      Module.finrank ℚ ℚ⟮weight b m⟯ ≤ 2*k^2+k+1) ∧
    (∀ b v C, Competitor k b v C → ∃ m : Z 3, m ≠ 0 ∧ regular C m ∧
      ℚ⟮weight b m⟯ = reebField b ∧
      (Module.finrank ℚ ℚ⟮v⟯ = 2*k^2+k+1 →
        ℚ⟮v⟯ = reebField b ∧ Module.finrank ℚ ℚ⟮weight b m⟯ = 2*k^2+k+1)) ∧
    IsGreatest (weightDegrees k) (2*k^2+k+1) := by
  refine ⟨fun _ _ _ => Competitor.weight_bound,?_,?_,?_⟩
  · intro b v C h
    obtain ⟨m,hn,hr,e⟩ := h.generator
    refine ⟨m,hn,hr,e,fun hv => ⟨h.bound.2.2.2.2.2 hv,?_⟩⟩
    rw [e,← h.bound.2.2.2.2.2 hv,hv]
  · obtain ⟨b,v,C,h,hv⟩ := volume_attainment k
    obtain ⟨m,hn,hr,e⟩ := h.generator
    exact ⟨b,v,C,h,m,hn,hr,by rw [e,← h.bound.2.2.2.2.2 hv,hv]⟩
  · rintro r ⟨b,v,C,h,m,hn,hr,rfl⟩
    exact (h.weight_bound m hn hr).2.2.2.2

end Toric
