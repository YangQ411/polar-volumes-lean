import MakeFrame
import IntrinsicCone
import Angular
import Translate
import Planes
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

def actT (g : T) (x : X) := g • x

theorem localCone (c : Intrinsic d b M r) :
    ConnectedSpace d.H ∧ b ∉ d.K ∧
    ∃ (B : Splitting d.H d.K) (δ : ℝ) (σ : D → X)
      (f : PartialDiffeomorph model 𝓘(ℝ,V) (Circle × D) X ∞)
      (k : ConeChart actT (evaluations B b ∘ M) (Metric.ball (1/2:ℝ) δ) (δ^2/2)),
      σ P4.center = d.p ∧ IsTube (coordinates B) σ rot P4.center δ f ∧
      k.e.source = f.target ∧ k.split = coordinates B ∧
      ⇑k.e = ConeChart.rearrange.symm ∘ f.symm ∧
      TauCeti.IsConvexChart M f.target ∧
      ∀ y ∈ f.target, f.target ∩ M ⁻¹' {M y} = range (fun g : T => g • y) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℂ V
  let g := c.geometry
  obtain ⟨level,hb⟩ := g.start
  obtain ⟨a⟩ := makeFrame d b hb
  obtain ⟨e,he,ha⟩ := linearize g.two d.A d.p g.chart a.B
  obtain ⟨R,hR,hm⟩ := near a he
  let q := g.tensors e he
  let ν := evaluations a.B b ∘ M
  have h0 := hm (Metric.mem_ball_self hR)
  rw [lin_zero] at h0
  obtain ⟨p1⟩ := plane q a true hR hm (angular q a ha true)
  obtain ⟨p2⟩ := plane q a false hR hm (angular q a ha false)
  have hz : P5.radial (ν ∘ disk a e) P4.center = 1/2 := by
    change M (disk a e P4.center) b = 1/2
    rw [disk_zero a he,level]
  obtain ⟨s,hs,c₁,c₂,H⟩ := P5.both_factors hR hz (q.rad a h0)
    ((q.primitive b).comp (smooth_lin a).contDiffOn hm) p1 p2
  have hstab (t : T) (ht : t • disk a e P4.center = disk a e P4.center) :
      (coordinates a.B t).1 = 1 := by
    rw [disk_zero a he] at ht
    exact (a.B.inStabilizer (a.B.Q.symm t).1 (a.B.Q.symm t).2).mp
      (by rw [Prod.mk.eta,a.B.Q.apply_symm_apply]; exact ht)
  obtain ⟨ρ,j,hj,δ,_,f,k,ht,hk,hsp,hh,_⟩ := P5.Factors.cone
    (I := 𝓘(ℝ,V)) (split := coordinates a.B) (σ := disk a e) (ν := ν) H
    (fun h v hv => rotate_disk a ha h v (hm (Metric.ball_subset_ball hs hv))) hstab
    g.translate (localOrbit a he (Motion.ofSmooth2 g.chart g.two))
    (fun t y => congrArg (evaluations a.B b) (g.invariant t y))
  refine ⟨(d.corner b hb).2.2.1,hb,a.B,δ,_,f,k,?_,ht,hk,hsp,hh,?_⟩
  · rw [Function.comp_apply,hj.start]; exact disk_zero a he
  · have z := ConeChart.dual a.B b k hb
    rwa [hk] at z
#check localCone
#print axioms localCone
end P3
