import Results.LinkMass
import Results.ReebContact
import Results.RadialConclusion

noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Moment Comparison Flow Set Filter Patch Levi Transverse Dynamics
open PentagonToric (Vec)
open scoped ContDiff Topology Real IntermediateField

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}

def LinkData (c : ChartConclusion v z S)
    (hp : ReebSlice.positive v (direction z)) (cov : Covering v) (r d : ℕ) : Prop :=
  let φ := c.choose
  let τ := c.choose_spec.2.1
  Section.SmoothLevel (Section.potential_data cov c) hp cov ∧
  (∀ (P : Patch v) (x : UnitLevel φ) (s : ℝ),
    (orbit φ τ z s x).val ∈ P.source →
    let γ := fun t : ℝ => P.read (orbit φ τ z t x).val
    HasDerivAt γ (deriv γ s) s ∧
      ∀ u : W, ReebAt (φ ∘ P.write) (γ s) u ↔ u = deriv γ s) ∧
  Nonempty (UnitAddTorus (Fin r) ≃ₜ ↥(closure (range (orbit φ τ z)))) ∧
  (∀ P : Patch v,
    BijOn (sectionMap S z P) (univ ×ˢ angles)
      {x | x ∈ Transfer.regularOrbit v ∧ 2 * φ x = 1} ∧
    IsIntegral ℚ (area S P φ / π^3) ∧
    Module.finrank ℚ ℚ⟮area S P φ / π^3⟯ = d) ∧
  d ≠ 2^(r-1)

theorem of_chart {F : Fan ι} (c : ChartConclusion v z S)
    (hv : ∀ u i, GoodCone.form (v i) u = u.1 + dot (F.p i) u.2)
    {hp : ReebSlice.positive v (direction z)} {cov : Covering v}
    {r d : ℕ} {O : Set T₃} (m : Statement F z r d O)
    (smooth : Section.SmoothLevel (Section.potential_data cov c) hp cov)
    (orbitData : Nonempty (UnitAddTorus (Fin r) ≃ₜ
      ↥(closure (range (orbit c.choose c.choose_spec.2.1 z))))) :
    LinkData c hp cov r d := by
  obtain ⟨hz,_,_,_,er,_,_,hi,hd,_,_,hne⟩ := m
  refine ⟨smooth,reeb_velocity c,orbitData,fun P => ?_,hne⟩
  obtain ⟨hb,eq⟩ := regular F hv hz S P c
  refine ⟨hb,?_⟩
  rw [eq,← er]
  exact ⟨hi,hd⟩

theorem pentagon (hz : z ∈ interior PentagonGeometry.fan.body)
    (D : Label.Data PentagonToric.ray PentagonGeometry.fan z) :
    LinkData (pentagon_chart hz D).1
      ((ReebSlice.positive_iff _ _ GoodCone.Pentagon.dual_eq _).mpr hz) Pentagon.covered 3 11 :=
  of_chart _ GoodCone.Pentagon.dual_eq (pentagon_chart hz D).2.1
    (Section.pentagon_smooth hz D) (pentagon_link hz D)

theorem hexagon (hz : z ∈ interior HexagonFan.fan.body)
    (D : Label.Data HexagonToric.ray HexagonFan.fan z) :
    LinkData (hexagon_chart hz D).1
      ((ReebSlice.positive_iff _ _ GoodCone.Hexagon.dual_eq _).mpr hz) Hexagon.covered 2 3 := by
  obtain ⟨_,_,_,_,m,_⟩ := (hexagon_chart hz D).2
  exact of_chart _ GoodCone.Hexagon.dual_eq m
    (Section.hexagon_smooth hz D) (hexagon_link hz D)

#print axioms pentagon
#print axioms hexagon
end PolarVolumes.Analytic.LinkIntegral
