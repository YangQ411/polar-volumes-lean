import Geo.Global

/-! Extension of the orbit theorem to the original positive cone.
The point with zero radius is excluded. -/
open Set P2B P3A
noncomputable section
namespace Geo

variable {Y X : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace X]
  [MulAction T X] [ContinuousSMul T X] {M : Y → P6.Dual}

theorem Global.cone (h : Global M) (b : E 3) (level : ∀ y, M y b = 1/2)
    (μ : X → P6.Dual) (r : X → ℝ) (pr : X → Y)
    (pos : ∀ x, 0 < r x)
    (sep : ∀ x y, r x = r y → pr x = pr y → x = y)
    (fixed : ∀ g : T, ∀ x, r (g • x) = r x)
    (compat : ∀ g : T, ∀ x, pr (g • x) = g • pr x)
    (hom : ∀ x, μ x = r x ^ 2 • M (pr x)) :
    (∀ x, 0 < μ x b) ∧
    (∀ x y, μ x = μ y ↔ r x = r y ∧ M (pr x) = M (pr y)) ∧
    (∀ x, μ ⁻¹' {μ x} = range (fun g : T => g • x)) ∧
    (∀ v ∈ range μ, IsConnected (μ ⁻¹' {v})) := by
  have norm (x : X) : μ x b = r x ^ 2 / 2 := by
    rw [hom, smul_apply, smul_eq_mul, level, mul_one_div]
  have eq (x y : X) : μ x = μ y ↔ r x = r y ∧ M (pr x) = M (pr y) := by
    constructor
    · intro he
      have ha := norm x
      rw [he,norm] at ha
      have hr : r x = r y :=
        (sq_eq_sq₀ (pos x).le (pos y).le).mp (by linarith only [ha])
      rw [hom,hom,hr] at he
      exact ⟨hr,(smul_right_inj (pow_ne_zero 2 (pos y).ne')).mp he⟩
    · rintro ⟨hr,he⟩
      rw [hom,hom,hr,he]
  have fiber (x : X) : μ ⁻¹' {μ x} = range (fun g : T => g • x) := by
    ext y
    change μ y = μ x ↔ ∃ g : T, g • x = y
    rw [eq,h.orbit_iff]
    constructor
    · rintro ⟨hr,g,hg⟩
      exact ⟨g,sep _ _ ((fixed g x).trans hr.symm) ((compat g x).trans hg)⟩
    · rintro ⟨g,rfl⟩
      exact ⟨fixed g x,g,(compat g x).symm⟩
  refine ⟨fun x => ?_,eq,fiber,?_⟩
  · rw [norm]
    exact div_pos (sq_pos_of_pos (pos x)) (by norm_num)
  · rintro _ ⟨x,rfl⟩
    rw [fiber]
    exact isConnected_range (continuous_id.smul (continuous_const (y := x)))

#check Global.cone
#print axioms Global.cone
end Geo
