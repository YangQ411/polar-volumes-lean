import RoundTwo.DReal
import RoundTwo.ClearingModel
import RoundTwo.Minimum

/-! # The genuine polar minimum as a valid complex critical value -/

noncomputable section
namespace RoundTwo.EReal
open Gen PolarVolumes.Incidence PolarVolumes.Area Polygon

variable {n : ℕ}

def liftPoint (x : ℝ × ℝ) : ℂ × ℂ := (algebraMap ℝ ℂ x.1, algebraMap ℝ ℂ x.2)

/-- The displacement uses the very same reference as the normalized facets. -/
structure AtMinimum (a : Index n → ℝ × ℝ) (P : Fan (Index n)) (b z : Plane) : Prop where
  positive : 0 < P.polarArea z
  gaps : ∀ i, 0 < gap a i (xy (z - b))
  stationary : critical (σ n) a (xy (z - b))
  valid : Clearing.localized (σ n) a 0 (xy (z - b))
  nonzero : Clearing.atPair (xy (z - b)) (N a * D a) ≠ 0
  value : Clearing.value (σ n) a 0 (xy (z - b)) = P.polarArea z
  validComplex : Clearing.localized (σ n) (Fiber.liftRows a) 0 (liftPoint (xy (z - b)))
  valueComplex : Clearing.value (σ n) (Fiber.liftRows a) 0 (liftPoint (xy (z - b))) =
    algebraMap ℝ ℂ (P.polarArea z)

structure MinimumOn (a : Index n → ℝ × ℝ) (P : Fan (Index n)) (b : Plane) : Prop where
  unique : ∃! z, z ∈ interior P.body ∧ IsMinOn P.polarArea (interior P.body) z
  at_min : ∀ z, z ∈ interior P.body → IsMinOn P.polarArea (interior P.body) z →
    AtMinimum a P b z

theorem on_fan (P : Fan (Index n)) (hn : P.next = σ n) (b : Plane)
    (hb : b ∈ interior P.body) : MinimumOn (facets P b) P b := by
  refine ⟨P.uniqueMinimum ⟨b,hb⟩,?_⟩
  intro z hz hm
  have hσ : cyclic P = σ n := Equiv.ext fun i => congrFun hn i
  have valid := (Clearing.minimum_iff 0 P b z hb hz).mp hm
  obtain ⟨hne,_,_,_,he⟩ := Clearing.minimum_value 0 P b z hb hz hm
  rw [hσ] at valid hne he
  let g := IsScalarTower.toAlgHom ℚ ℝ ℂ
  have vc := Clearing.map_localized _ _ _ _ g (Cyclic.rotate_ne n) valid
  have ec := Clearing.value_natural _ _ _ _ g (Cyclic.rotate_ne n) valid
  rw [← he] at ec
  exact ⟨Minimum.positive P z hz, (Minimum.strict_chart P b z hb).mp hz,
    (Clearing.localized_iff _ _ _ _ (Cyclic.rotate_ne n)).mp valid,
    valid,hne,he.symm,vc,ec.symm⟩

/-- The universal correspondence does not need an exceptional polynomial. -/
structure Statement (n : ℕ) : Prop where
  fan : ∀ P : Fan (Index n), P.next = σ n → ∀ b ∈ interior P.body, MinimumOn (facets P b) P b
  strict : ∀ a ∈ strictRows (σ n),
    ∃ P : Fan (Index n), P.next = σ n ∧ 0 ∈ interior P.body ∧ facets P 0 = a ∧
      Set.range P.p = P.body.extremePoints ℝ ∧ (∀ i, Edge P.p i (σ n i)) ∧
      (∀ i j, P.slack j (P.p i) = 0 ↔ i = j ∨ i = σ n j) ∧ MinimumOn a P 0

theorem real (n : ℕ) : Statement n := by
  refine ⟨on_fan,?_⟩
  intro a ha
  obtain ⟨P,hn,hb,hf,he,hp,hs⟩ := DChamber.realize n a ha
  exact ⟨P,hn,hb,hf,he,hp,hs,hf ▸ on_fan P hn 0 hb⟩

end RoundTwo.EReal
