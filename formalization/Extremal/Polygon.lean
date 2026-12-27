import Extremal.Cap
import Extremal.Arithmetic
noncomputable section
open Set MeasureTheory PolarVolumes.Area RoundTwo P3A P2B Geo Module Matrix
open scoped ENNReal Real Matrix
namespace Extremal
set_option maxHeartbeats 1700000
set_option maxRecDepth 2400
variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]
  {m : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} {μ : X → P6.Dual}
  {L : P6.Dual} {mass : ℝ}

def cap (ρ : Measure X) (μ : X → P6.Dual) (u : E 3) : ℝ :=
  (ρ {x | μ x u ≤ 1/2}).toReal

def Good (W : Finset (Z 3)) (u : E 3) : Prop :=
  ∀ v, positive W v → v ≠ 0 → 0 < v u

def Balanced (ρ : Measure X) (μ : X → P6.Dual) (W : Finset (Z 3)) (L : P6.Dual)
    (b : E 3) (mass : ℝ) : Prop :=
  6 * cap ρ μ b = mass ∧ ∀ u, Good W u → L u = 3 → cap ρ μ b ≤ cap ρ μ u

def Pushed (ρ : Measure X) (μ : X → P6.Dual) (W : Finset (Z 3)) : Prop :=
  Measure.map (coords ∘ μ) ρ =
    ENNReal.ofReal ((2*π)^3) • (volume : Measure (E 3)).restrict (coords '' {v | positive W v})

theorem cap_value (hm : Measurable (coords ∘ μ)) (hp : Pushed ρ μ W) (u : E 3) :
    cap ρ μ u = (2*π)^3 * (volume (half u ∩ (coords '' {v | positive W v}))).toReal := by
  have eq : {x | μ x u ≤ 1/2} = (coords ∘ μ) ⁻¹' half u := by
    ext x
    exact (show μ x u ≤ 1/2 ↔ u ⬝ᵥ coords (μ x) ≤ 1/2 by rw [dot_coords])
  unfold Pushed at hp
  rw [cap,eq,← Measure.map_apply hm (half_measurable u),hp,smul_apply,
    Measure.restrict_apply (half_measurable u), smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem SliceFrame.cap_formula (a : SliceFrame L) (g : Polyhedral m b W)
    (hl : ∀ n ∈ W, L (ivec n) = 1) (hm : Measurable (coords ∘ μ)) (hp : Pushed ρ μ W)
    (x : Plane) (hx : x ∈ interior (a.body W)) :
    6 * cap ρ μ (a.dir x) / π^3 =
      ((2 / (27 * |a.Q.det|) : ℚ) : ℝ) * Minimum.area (a.body W) x := by
  have he := a.cut_measure x hl
  have hs := FC.scaled a.sites_finite a.sites_rat (three g).1 (a.count g hl) hx
    (show (0:ℝ) < 3 by norm_num) (show (0:ℝ) < 1/2 by norm_num)
  rw [← SliceFrame.body,he] at hs
  have hD : 0 < |a.A.det| := abs_pos.mpr a.reg
  rw [cap_value hm hp]
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_abs,← a.rationalDet]
  norm_num
  field_simp
  linarith

theorem polygon (g : Polyhedral m b W)
    (hb : L b = 3) (hl : ∀ n ∈ W, L (ivec n) = 1)
    (hm : Measurable (coords ∘ μ)) (hp : Pushed ρ μ W)
    (hr : Balanced ρ μ W L b mass) :
    (∀ j, ∃ q : ℚ, (q : ℝ) = coords L j) ∧
      (∃ a : SliceFrame L, (a.body W).extremePoints ℝ = a.sites W ∧
        Nonempty (Fin W.card ≃ (a.body W).extremePoints ℝ)) ∧
      Diagram W.card (mass / π^3) := by
  obtain ⟨a⟩ := make_frame g hl
  let z := (3:ℝ)⁻¹ • a.pt b
  have hz := a.reeb_interior g hl hb
  have hD : a.Q.det ≠ 0 := by
    intro he
    apply a.reg
    change a.A.det = 0
    rw [a.rationalDet,he];norm_num
  have hq : 0 < (2 / (27 * |a.Q.det|) : ℚ) := by positivity
  have ez := a.cap_formula g hl hm hp z hz
  rw [show a.dir z = b from a.reconstruct hb] at ez
  refine ⟨a.ratL,⟨a,a.vertices g hl,a.count g hl⟩,(three g).1,a.sites W,z,_,
    a.sites_finite,a.sites_rat,a.count g hl,hz,?_,hq,by rw [← hr.1];exact ez⟩
  intro x hx
  have le := hr.2 (a.dir x) (a.inside hx hl) (a.charge_dir x)
  have lt : 0 < ((2 / (27 * |a.Q.det|) : ℚ) : ℝ) := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ lt
  change _ * Minimum.area (a.body W) z ≤ _ * Minimum.area (a.body W) x
  rw [← ez,← a.cap_formula g hl hm hp x hx]
  gcongr

end Extremal
#print axioms Extremal.polygon