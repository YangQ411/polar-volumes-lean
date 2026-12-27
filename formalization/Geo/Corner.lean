import Geo.Germ
noncomputable section
open P3A P2B P3 Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
variable {d : Base X V} {b : E 3} {M : X → P6.Dual} {r : X → ℝ} {e : OpenPartialHomeomorph X V}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
variable [T2Space X] [ConnectedSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [IsManifold 𝓘(ℝ,V) ∞ X] [ContinuousSMul T X] [FaithfulSMul T X] 

set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 5000


variable {Y E' A : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace A]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A}

theorem cornerModel (c : AtUnit d b M r) (hr : finrank ℝ d.K = 2)
    (i : Y → X) (pr : X → Y) (hi : ContMDiff I 𝓘(ℝ,V) ∞ i) (hp : ContMDiff 𝓘(ℝ,V) I ∞ pr)
    (left : Function.LeftInverse pr i) (unit : ∀ y, r (i y) = 1)
    (right : ∀ x, r x = 1 → i (pr x) = x)
    (compat : ∀ (g : T) y, i (g • y) = g • i y) :
    ∃ (B : Splitting d.H d.K) (δ : ℝ)
      (f : PartialDiffeomorph P4.linkModel I (Circle × P4.Z) Y ∞)
      (j : P6.Chart (fun (t : T) y => t • y) (fun y => (P6.evaluations B b (M (i y))).2) (δ^2/2)) (q : Germ (M ∘ i) b (pr d.p)),
      0 < δ ∧ f.source = P4.cyl Circle 0 δ ∧ j.e.source = f.target ∧
      j.split = P6.coordinates B ∧ ⇑j.e = ⇑f.symm ∧ q.U = f.target ∧ q.W = {B.U (0,coordZ 0),B.U (0,coordZ 1)} ∧
      Nonempty (↥(f.target \ range (fun g : T => g • pr d.p)) ≃ₜ
        Circle × ↥(P6.Chart.punctured (δ^2/2))) := by
  obtain ⟨B,δ,f,j,hδ,hs,ht,hsp,hf,hin,_,_,pun⟩ :=
    P3.localLink (c.pilot hr) i pr hi hp left unit right (fun t y => t • y) compat
  have hz : cornerTest B (M ∘ i) (pr d.p) = 0 := by
    have ha (k : Fin 2) : M (i (pr d.p)) (ivec (B.U (0,coordZ k))) = 0 := by
      rw [right _ c.unit,B.realAxis]
      exact c.level_zero _ (B.F.symm (ivec (coordZ k))).property
    exact Prod.ext (ha 0) (ha 1)
  obtain ⟨q,hq,hw⟩ := cornerGerm (m := M ∘ i) (b := b) B c.stabilizer.2.2.1
    (fun y => by rw [Function.comp_apply,c.level,unit,one_pow]) j (ht.symm ▸ hin) hz
  exact ⟨B,δ,f,j,q,hδ,hs,ht,hsp,hf,hq.trans ht,hw,pun⟩
end Geo
#check Geo.cornerModel
#print axioms Geo.cornerModel
