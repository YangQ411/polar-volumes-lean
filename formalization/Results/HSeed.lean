import Results.GPathPolygon
import Results.EinsteinSection
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse LocalLift Set Patch Input
open PentagonToric (Vec)
open scoped ContDiff Real Matrix IntermediateField
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 24000
set_option synthInstance.maxHeartbeats 400000

structure Seed {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι}
    (ht : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (cov : Covering v) (r n : ℕ) (z : Plane) where
  hz : z ∈ interior F.body
  ref : Plane → ℝ
  q : Plane → Plane
  T : PathData (body v z) ref q
  entropy : EntropyReference ht hv T.target ref q
  f : Plane → ℝ
  p : Plane → Plane
  scalar : ℝ
  D : Label.Data v F z
  terminal : TerminalPair ht hv hz T f p scalar D
  hp : ReebSlice.positive v (Comparison.direction z)
  chart : ChartConclusion v z (D.primal hz hv ht)
  sectionData : EinsteinSection chart cov hp F r n

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι}
    {ht : ∀ i, (v i).2.2 = 1}
    {hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2}
    {cov : Covering v} {r n : ℕ} {z : Plane}

theorem Seed.scaling (s : Seed ht hv cov r n z) :
    let S := s.D.primal s.hz hv ht
    ∀ x, S.q ((3:ℝ) • x) = s.p x ∧
      jacobian s.p x = 9 * Real.exp (-S.ψ ((3:ℝ) • x)) := by
  intro S x
  change (s.D.primal s.hz hv ht).q _ = _ ∧ _ = 9 * Real.exp (-(s.D.primal s.hz hv ht).ψ _)
  rw [s.terminal.gradientScale, s.terminal.psi, smul_smul, show (1/3:ℝ)*3=1 by norm_num,
      one_smul,s.terminal.density, neg_sub]
  exact ⟨rfl,rfl⟩

abbrev PSeed := Seed PentagonToric.height_one GoodCone.Pentagon.dual_eq Pentagon.covered 3 11
abbrev HSeed := Seed HexagonToric.height_one GoodCone.Hexagon.dual_eq Hexagon.covered 2 3

theorem pentagon_seed :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) ∧ Nonempty (PSeed z) := by
  obtain ⟨z,m,b,h⟩ := pentagon_path_II_endpoint
  obtain ⟨hz,J,hJ,A,H,φ,q,T,hr,_,_,_,_,_,_,f,p,c,D,u⟩ := h
  exact ⟨z,m,b,⟨⟨hz,φ,q,T,hr,f,p,c,D,u,(ReebSlice.positive_iff _ _ GoodCone.Pentagon.dual_eq _).mpr hz,(pentagon_chart hz D).1,pentagon_section hz D⟩⟩⟩

theorem hexagon_seed :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧ Nonempty (HSeed ![1,3*a]) := by
  obtain ⟨a,ha,he,m,b,h⟩ := hexagon_path_II_endpoint
  obtain ⟨hz,J,hJ,A,H,φ,q,T,hr,_,_,_,_,_,_,f,p,c,D,u⟩ := h
  exact ⟨a,ha,he,m,b,⟨⟨hz,φ,q,T,hr,f,p,c,D,u,(ReebSlice.positive_iff _ _ GoodCone.Hexagon.dual_eq _).mpr hz,(hexagon_chart hz D).1,hexagon_section hz D⟩⟩⟩

#print axioms Seed.scaling
#print axioms pentagon_seed
#print axioms hexagon_seed
end PolarVolumes.Analytic.LinkIntegral
