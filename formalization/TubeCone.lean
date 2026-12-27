import OrbitTube

/-! P4–P6 interface. Retain the orbit parametrization and the smooth inverse
when packaging the cone chart in the coordinate order used by the orbit lemmas. -/
noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace P4

def values (v : D) : P6.Values := (v.1, P6.energy v.2.1, P6.energy v.2.2)

variable {G Y E A : Type*} [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace A]
  [ChartedSpace A Y] {I : ModelWithCorners ℝ E A}
  [Group G] [MulAction G Y]
  {split : G ≃* P6.Tor} {σ : D → Y} {ν : Y → P6.Values}

/-- Synthesize a smooth invariant tube and a P6 chart of exactly the same set.
The normal moments are only required on the transverse parametrization. -/
theorem cone {R : ℝ} (hR : 0 < R)
    [T2Space Y] [TopologicalSpace.PseudoMetrizableSpace Y]
    (heq : ∀ h v, v ∈ Metric.ball center R → σ (rot h v) = split.symm (1,h) • σ v)
    (hstab : ∀ g : G, g • σ center = σ center → (split g).1 = 1)
    (hs : ∀ g : G, ContMDiff I I ∞ (fun y : Y => g • y))
    (hbase : IsLocalDiffeomorphAt model I ∞ (extend split σ) (1,center))
    (hn : ∀ v ∈ Metric.ball center R, ν (σ v) = values v)
    (hinv : ∀ (g : G) y, ν (g • y) = ν y) :
    ∃ r : ℝ, r ≤ R ∧ ∃ (e : PartialDiffeomorph model I (Circle × D) Y ∞)
      (c : P6.ConeChart (fun (g : G) (y : Y) => g • y) ν
        (Metric.ball (1/2 : ℝ) r) (r^2/2)),
      IsTube split σ rot center r e ∧ c.e.source = e.target ∧ c.split = split ∧
      ⇑c.e = P6.ConeChart.rearrange.symm ∘ e.symm ∧
      TauCeti.IsConvexChart ν e.target ∧
      ∀ y ∈ e.target, e.target ∩ ν ⁻¹' {ν y} = range (fun g : G => g • y) := by
  obtain ⟨r, hr, e, h⟩ := tube (I := 𝓡 1) split σ hR rot
    (fun g v => rot_dist g v (1/2)) heq hstab hs hbase
  obtain ⟨c,hc,hsp,hf⟩ := P6.from_tube h ν hinv
    (fun v hv => hn v (Metric.ball_subset_ball hr hv))
  refine ⟨r,hr,e,c,h,hc,hsp,funext hf,?_,?_⟩
  · rw [← hc]
    exact c.isConvexChart
  · rw [← hc]
    exact fun _ hy => c.fiber hy

end P4

#check P4.cone
#print axioms P4.cone
