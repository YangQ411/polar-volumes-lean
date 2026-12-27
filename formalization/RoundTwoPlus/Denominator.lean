import RoundTwoPlus.Domain

noncomputable section
namespace RoundTwoPlus
open RoundTwo RoundTwo.Gen PolarVolumes.Area

/-- A common integer denominator in the real embedding, including singleton families. -/
theorem commonDenominator {ι : Type} [Fintype ι] (f : ι → ℚ) :
    ∃ M : ℕ, 0 < M ∧ ∃ c : ι → ℤ, ∀ i, (c i : ℝ) = M * (f i : ℝ) := by
  let M := ∏ i, (f i).den
  have pos : 0 < M := Finset.prod_pos fun i _ => (f i).den_pos
  have hd (i : ι) : (f i).den ∣ M :=
    Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  choose b hb using hd
  refine ⟨M, pos, fun i => (b i : ℤ) * (f i).num, fun i => ?_⟩
  have hn : ((f i).den : ℝ) ≠ 0 := by exact_mod_cast (f i).den_ne_zero
  rw [hb i, Rat.cast_def]
  push_cast
  field_simp

def Clears {k : ℕ} (P : Fan (Index k)) (M : ℕ) : Prop :=
  ∀ i j, ∃ a : ℤ, (a : ℝ) = (M : ℝ) * P.p i j

def IntegralVertices {k : ℕ} (P : Fan (Index k)) : Prop :=
  ∀ i j, ∃ a : ℤ, (a : ℝ) = P.p i j

theorem denominator {k : ℕ} {q : Index k → ℚ × ℚ} {P : Fan (Index k)}
    (h : Realizes k q P) : ∃ M : ℕ, 0 < M ∧ Clears P M := by
  choose f hf using fun u : Index k × Fin 2 => h.rational u.1 u.2
  obtain ⟨M,hM,c,hc⟩ := commonDenominator f
  refine ⟨M,hM,fun i j => ⟨c (i,j),?_⟩⟩
  exact (hc (i,j)).trans (congrArg (fun x : ℝ => (M : ℝ) * x) (hf (i,j)))

end RoundTwoPlus
