import RoundTwo.FOrbit
import Mathlib.Analysis.Convex.Topology

/-! # From a complex torus orbit to regular moment coordinates -/
noncomputable section
open Set Filter PolarVolumes.Area
namespace RoundTwo.FG
open FC FA

/-- Logarithmic variables are in the original ordered real basis. The
tilts are the convex potential minus a linear functional. The data
record the tangent-plane and growth tests for this potential. -/
structure Potential (P : Set Plane) (F : Moment → Moment) where
  tilt : Moment → Moment → ℝ
  linear : ∀ u v a b, a + b = (1:ℝ) → ∀ t,
    tilt (a • u + b • v) t = a * tilt u t + b * tilt v t
  cont : ∀ y, Continuous (tilt y)
  growth : ∀ u, Tendsto (tilt (F u)) (cocompact Moment) atTop
  strict : ∀ u t, u ≠ t → tilt (F u) u < tilt (F u) t
  stationary : ∀ y t, (∀ w, tilt y t ≤ tilt y w) → F t = y
  openMap : IsOpenMap F
  support : closure (range F) = cone P

variable {P : Set Plane} {F : Moment → Moment} {L : Type} {x : Plane}

theorem log_injective (a : Potential P F) : Function.Injective F := by
  intro u v e
  by_contra h
  have hu := a.strict u v h
  rw [e] at hu
  exact (a.strict v u (Ne.symm h)).not_ge hu.le

theorem log_image (a : Potential P F) : range F = interior (cone P) := by
  have cv : Convex ℝ (range F) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ c d hc hd e
    let y := c • F u + d • F v
    have b : ∀ᶠ t in cocompact Moment, a.tilt y 0 ≤ a.tilt y t := by
      filter_upwards [(a.growth u).eventually (eventually_ge_atTop (a.tilt (F u) 0)),
        (a.growth v).eventually (eventually_ge_atTop (a.tilt (F v) 0))] with t hu hv
      dsimp [y]
      rw [a.linear _ _ _ _ e, a.linear _ _ _ _ e]
      exact add_le_add (mul_le_mul_of_nonneg_left hu hc) (mul_le_mul_of_nonneg_left hv hd)
    obtain ⟨t,ht⟩ := (a.cont y).exists_forall_le' _ b
    exact ⟨t,a.stationary y t ht⟩
  have op := a.openMap.isOpen_range
  rw [← a.support, cv.interior_closure_eq_interior_of_nonempty_interior
    (by rw [op.interior_eq]; exact range_nonempty _), op.interior_eq]

/-- Polar form of the open complex torus. Lower orbit charts need only
supply a vanishing facet function, not a stabilizer classification. -/
structure PolarOrbit (L : Type) (P : Set Plane) (x : Plane) extends Contact L x where
  act : Angle → ℝ × L → ℝ × L
  zero : ∀ p, act 0 p = p
  add : ∀ u v p, act (u + v) p = act u (act v p)
  periods : ∀ u, equivalent u 0 → ∀ p, act u p = p
  radius : ∀ u p, (act u p).1 = p.1
  invariant : ∀ u p, toContact.mom (act u p) = toContact.mom p
  into : ∀ p, 0 < p.1 → toContact.mom p ∈ cone P
  realPart : Moment → ℝ × L
  positive : ∀ t, 0 < (realPart t).1
  phases : ∀ t u v, act u (realPart t) = act v (realPart t) → equivalent u v
  decomposition : ∀ p, 0 < p.1 →
    (∃ t u, act u (realPart t) = p) ∨ (∃ w ∈ P, height w (toContact.mom p) = 0)
  potential : Potential P (toContact.mom ∘ realPart)

theorem no_facet {y : Moment} (hy : y ∈ interior (cone P)) {w : Plane} (hw : w ∈ P) :
    height w y ≠ 0 := by
  have op : IsOpen ((fun t : ℝ => (y.1,y.2-t)) ⁻¹' interior (cone P)) :=
    isOpen_interior.preimage (by fun_prop)
  obtain ⟨ε,he,hin⟩ := Metric.isOpen_iff.mp op 0 (by simpa using hy)
  have h : (y.1,y.2-ε/2) ∈ cone P := interior_subset (hin (show ε/2 ∈ Metric.ball (0:ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith))
  have g := h w hw
  unfold height at g ⊢
  dsimp at g
  linarith

variable (a : PolarOrbit L P x)
theorem log_polar (p : ℝ × L) (hp : 0 < p.1) (hi : a.toContact.mom p ∈ interior (cone P)) :
    ∃ t u, a.act u (a.realPart t) = p := by
  rcases a.decomposition p hp with h | ⟨w,hw,he⟩
  · exact h
  · exact (no_facet hi hw he).elim

def PolarOrbit.toOrbits (b : PolarOrbit L P x) : Orbits L P x where
  toContact := b.toContact
  act := b.act
  zero := b.zero
  add := b.add
  periods := b.periods
  radius := b.radius
  invariant := b.invariant
  into := b.into
  orbit := by
    intro p q hp hq hi e
    obtain ⟨t,u,rfl⟩ := log_polar b p hp hi
    obtain ⟨s,v,rfl⟩ := log_polar b q hq (e ▸ hi)
    rw [b.invariant,b.invariant] at e
    have h : t = s := log_injective b.potential e
    subst s
    exact ⟨v-u,by rw [← b.add,sub_add_cancel]⟩
  free := by
    intro p hp hi u hu
    obtain ⟨t,v,rfl⟩ := log_polar b p hp hi
    rw [← b.add] at hu
    obtain ⟨m,hm⟩ := b.phases _ _ _ hu
    exact ⟨m,fun i => by simpa using hm i⟩
  sec := b.realPart ∘ Function.invFun (b.toContact.mom ∘ b.realPart)
  lift := by
    intro y hy
    rw [← log_image b.potential] at hy
    exact ⟨b.positive _,Function.invFun_eq hy⟩

end RoundTwo.FG
