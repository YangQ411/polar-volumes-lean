import RoundTwo.DChamber
import Results.Separation

noncomputable section
namespace RoundTwo.Fiber
open Gen PolarVolumes.Incidence PolarVolumes.Area Polygon
variable {n : ℕ}

def liftRows (a : Index n → ℝ × ℝ) := Cyclic.specialize a (algebraMap ℝ ℂ)

theorem lift_eval (a : Index n → ℝ × ℝ) (g : Params n) :
    tupleEval ℚ (liftRows a) g = algebraMap ℝ ℂ (tupleEval ℚ a g) := by
  suffices h : tupleEval ℚ (liftRows a) =
      (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp (tupleEval ℚ a) by
    exact DFunLike.congr_fun h g
  ext ⟨i,b⟩
  cases b <;> simp [tupleEval,liftRows,Cyclic.specialize]

def Meets (g : Params n) : Prop :=
  IsOpen (strictRows (σ n)) ∧
  ∃ a ∈ strictRows (σ n), tupleEval ℚ (liftRows a) g ≠ 0 ∧
    ∃ P : Fan (Index n), P.next = σ n ∧ 0 ∈ interior P.body ∧ facets P 0 = a ∧
      Set.range P.p = P.body.extremePoints ℝ ∧ (∀ i, Edge P.p i (σ n i)) ∧
      ∀ i j, P.slack j (P.p i) = 0 ↔ i = j ∨ i = σ n j

theorem meets {g : Params n} (hg : g ≠ 0) : Meets g := by
  obtain ⟨ho,a,ha⟩ := DChamber.chamber n
  have hn : (unpack ⁻¹' strictRows (σ n)).Nonempty := by
    let u : Index n × Bool → ℝ := fun i => if i.2 then (a i.1).2 else (a i.1).1
    have hu : unpack u = a := by funext i; rfl
    exact ⟨u,by rw [Set.mem_preimage,hu]; exact ha⟩
  obtain ⟨u,hu,he⟩ := meets_every_real_open hg _ (ho.preimage
    (show Continuous (unpack (ι := Index n)) by unfold unpack; fun_prop)) hn
  refine ⟨ho,unpack u,hu,?_,DChamber.realize n _ hu⟩
  rw [lift_eval]
  exact (map_ne_zero_iff _ (algebraMap ℝ ℂ).injective).mpr he

end RoundTwo.Fiber
