import RoundTwo.Bound
import Results.FanExtreme

/-! The unrestricted lattice degree set and a uniform attainment criterion. -/
noncomputable section
namespace RoundTwo.Sharpness
open PolarVolumes.Area IntermediateField

/-- Count the actual extreme points of the hull. Redundant lattice generators
are allowed. The observable is the ordinary minimum polar area. -/
def degrees (n : ℕ) : Set ℕ :=
  {d | ∃ s : Set Plane, s.Finite ∧ (∀ x ∈ s, ∀ i, ∃ a : ℤ, (a : ℝ) = x i) ∧
    (interior (convexHull ℝ s)).Nonempty ∧
    Nonempty (Fin n ≃ (convexHull ℝ s).extremePoints ℝ) ∧
    ∃ z ∈ interior (convexHull ℝ s),
      IsMinOn (Minimum.area (convexHull ℝ s)) (interior (convexHull ℝ s)) z ∧
      Module.finrank ℚ ℚ⟮Minimum.area (convexHull ℝ s) z⟯ = d}

variable {n d : ℕ}

theorem upper (hn : 3 ≤ n) {k : ℕ} (hk : k ∈ degrees n) : k ≤ budget n := by
  obtain ⟨s,hs,hi,ho,he,z,hz,hm,rfl⟩ := hk
  exact ((Bound.lattice hs hi ho hn he).2 z hz hm).2.2.2.2.2

variable (F : Fan (Fin n))

def Integral : Prop := ∀ i j, ∃ a : ℤ, (a : ℝ) = F.p i j

theorem extremes (hn : 3 ≤ n) : Nonempty (Fin n ≃ F.body.extremePoints ℝ) := by
  let _ : NeZero n := ⟨by omega⟩
  rw [F.extreme]
  exact ⟨Equiv.ofInjective F.p F.inj⟩

theorem integral_range (hi : Integral F) : ∀ x ∈ Set.range F.p, ∀ i, ∃ a : ℤ, (a : ℝ) = x i := by
  rintro _ ⟨j,rfl⟩
  exact hi j

theorem observed (z : Plane) : Minimum.area (convexHull ℝ (Set.range F.p)) z = F.polarArea z :=
  rfl

theorem maximum (hn : 3 ≤ n) (hi : Integral F) (z : Plane) (hz : z ∈ interior F.body)
    (hm : IsMinOn F.polarArea (interior F.body) z)
    (hd : Module.finrank ℚ ℚ⟮F.polarArea z⟯ = d) (hb : budget n = d) :
    IsGreatest (degrees n) d := by
  refine ⟨⟨Set.range F.p,Set.finite_range _,integral_range F hi,⟨z,hz⟩,
    extremes F hn,z,hz,hm,hd⟩,?_⟩
  intro k hk
  exact (upper hn hk).trans_eq hb

end RoundTwo.Sharpness
