import LocalCone
open P3A P2B P4 P6 Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace P3
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
variable {d : Point X V} {b : E 3} {M : X → P6.Dual} {e : OpenPartialHomeomorph X V}
variable [T2Space X] [ConnectedSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [IsManifold 𝓘(ℝ,V) ∞ X] [ContinuousSMul T X] [FaithfulSMul T X] {r : X → ℝ}

set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 5000


variable {Y E' A : Type*} [TopologicalSpace Y] [TopologicalSpace A]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A}

theorem localLink (c : Intrinsic d b M r)
    (i : Y → X) (pr : X → Y) (hi : ContMDiff I 𝓘(ℝ,V) ∞ i) (hp : ContMDiff 𝓘(ℝ,V) I ∞ pr)
    (left : Function.LeftInverse pr i) (unit : ∀ y, r (i y) = 1)
    (right : ∀ x, r x = 1 → i (pr x) = x)
    (act : T → Y → Y) (compat : ∀ g y, i (act g y) = g • i y) :
    ∃ (B : Splitting d.H d.K) (δ : ℝ)
      (f : PartialDiffeomorph linkModel I (Circle × P4.Z) Y ∞)
      (j : P6.Chart act (fun y => (evaluations B b (M (i y))).2) (δ^2/2)),
      0 < δ ∧ f.source = cyl Circle 0 δ ∧ j.e.source = f.target ∧
      j.split = coordinates B ∧ ⇑j.e = ⇑f.symm ∧ pr d.p ∈ f.target ∧
      TauCeti.IsConvexChart (M ∘ i) f.target ∧
      (∀ y ∈ f.target, f.target ∩ (M ∘ i) ⁻¹' {M (i y)} = range (fun g => act g y)) ∧
      Nonempty (↥(f.target \ range (fun g => act g (pr d.p))) ≃ₜ
        Circle × ↥(P6.Chart.punctured (δ^2/2))) := by
  obtain ⟨_,hb,B,δ,σ,f,k,hs,t,hk,hsp,hform,_⟩ := localCone c
  have pos (x : X) : 0 < r x := (c.radius x) ▸ (c.C x).pos
  obtain ⟨l,j,ls,lt,_,_,js,jsp,je,_⟩ :=
    P5.normalized_link t k hk hsp hform i pr hi hp left r pos unit right c.level act compat
  have hlev (y : Y) : M (i y) b = 1/2 := by rw [c.level,unit,one_pow]
  have hin : pr d.p ∈ l.target := by
    rw [lt,mem_preimage,right _ c.unit]
    exact t.orbit ⟨1,by simp only [one_smul,hs]⟩
  have hd := j.dual B b hb (M ∘ i) (fun y _ => Prod.ext (hlev y) rfl)
  rw [js] at hd
  refine ⟨B,δ,l,j,t.pos,ls,js,jsp,je,hin,hd.1,hd.2,?_⟩
  rw [← js] at hin ⊢
  refine ⟨j.puncturedProduct hin ?_⟩
  change (evaluations B b (M (i (pr d.p)))).2 = 0
  rw [right _ c.unit]
  have zero (k : Fin 2) : M d.p (ivec (B.U (0,coordZ k))) = 0 := by
    rw [B.realAxis,c.evaluation,ConeData.mu,c.base]
    have z : d.v (B.F.symm (ivec (coordZ k)) : E 3) = 0 :=
      (B.F.symm (ivec (coordZ k))).property
    rw [z,map_zero,mul_zero]
  exact Prod.ext (zero 0) (zero 1)

#check localLink
#print axioms localLink
end P3
