import OrbitCone
import TubeLink

/-! P4/P5 to P6, with the exact tube and the transported moment. -/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace P6

variable {G Y E A : Type*} [Group G] [TopologicalSpace Y] [MulAction G Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A] [ChartedSpace A Y]
  {J : ModelWithCorners ℝ E A}
  {s : G ≃* Tor} {σ : P4.D → Y} {r : ℝ}
  {e : PartialDiffeomorph P4.model J (Circle × P4.D) Y ∞}
  (t : P4.IsTube s σ P4.rot P4.center r e)
  (ν : Y → Values)
  (inv : ∀ g : G, ∀ y : Y, ν (g • y) = ν y)
  (norm : ∀ v ∈ Metric.ball P4.center r,
    ν (σ v) = (v.1, energy v.2.1, energy v.2.2))

include t inv norm in
theorem from_tube :
    ∃ c : ConeChart (fun g : G => fun y : Y => g • y) ν
        (Metric.ball (1/2 : ℝ) r) (r^2 / 2),
      c.e.source = e.target ∧ c.split = s ∧
      ∀ y, c.e y = ConeChart.rearrange.symm (e.symm y) := by
  let f := e.symm.toOpenPartialHomeomorph.trans ConeChart.rearrange.symm.toOpenPartialHomeomorph
  have hsrc : f.source = e.target := by
    ext y
    exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩
  have ht : f.target = Metric.ball (1/2 : ℝ) r ×ˢ tube (r^2/2) := by
    ext p
    change (p ∈ univ ∧ ConeChart.rearrange p ∈ e.source) ↔
      (p.1 ∈ Metric.ball (1/2 : ℝ) r ∧ p.2 ∈ tube (r^2/2))
    rw [t.source, and_iff_right (mem_univ _), P4.mem_cyl, Chart.tube_ball,
      show 2 * (r^2 / 2) = r^2 by ring, Real.sqrt_sq t.pos.le]
    rfl
  have hnorm (y : Y) (hy : y ∈ f.source) : ν y = coneMoment (f y) := by
    rw [hsrc] at hy
    have hp : e.symm y ∈ e.source := e.map_target hy
    rw [t.source] at hp
    have he : y = s.symm ((e.symm y).1,1) • σ (e.symm y).2 := by
      have he' : e (e.symm y) = y := e.right_inv hy
      rw [t.forward] at he'
      exact he'.symm
    exact (congrArg ν he).trans ((inv _ _).trans (norm _ hp.2))
  have hi (g : G) (y : Y) (hy : y ∈ f.source) : g • y ∈ f.source := by
    rw [hsrc] at hy ⊢
    exact t.inv g hy
  have heq (g : G) (y : Y) (hy : y ∈ f.source) :
      f (g • y) = coneAct (s g) (f y) := by
    rw [hsrc] at hy
    change ConeChart.rearrange.symm (e.symm (g • y)) = _
    rw [t.inverse _ _ hy]
    rfl
  exact ⟨⟨by have := t.pos; positivity, convex_ball _ _, Metric.mem_ball_self t.pos,
    f, ht, s, hi, heq, hnorm⟩, hsrc, rfl, fun _ => rfl⟩

end P6
#check P6.from_tube
#print axioms P6.from_tube
