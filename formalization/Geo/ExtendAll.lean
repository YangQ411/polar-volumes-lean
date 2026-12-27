import Geo.ExtendTube
import Geo.Unit

noncomputable section
open P3 P3A P2B Set Filter Topology Module
open scoped Manifold ContDiff

namespace Geo.Extend
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000

variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
  {d : Base X V} {b : E 3} {M : X → P6.Dual} {r : X → ℝ}

/-- A raw free orbit tube, with zero-centred transverse coordinates. -/
structure RawFree (d : Base X V) where
  free : d.H = ⊥
  e : OpenPartialHomeomorph X V
  good : Good d.p e
  F : (E 3 × E 3) ≃L[ℝ] V
  formula : ∀ x y, F (x,y) = d.v x + (-Complex.I) • d.v y
  R : ℝ
  Φ : PartialDiffeomorph freeModel 𝓘(ℝ,V) (P6.Tor × E 3) X ∞
  tube : P4.IsTube S0 (disk (slice F) e) rot0 0 R Φ
  near : MapsTo (slice F) (Metric.ball 0 R) e.target

/-- The first torus factor of the lattice splitting is the rotation. The
tube source is ordered by the complementary torus first, then the disk. -/
structure RawSide (d : Base X V) where
  B : SideSplit d.H d.K
  e : OpenPartialHomeomorph X V
  good : Good d.p e
  linear : ∀ k : d.H, ∀ y ∈ e.source, k.val • y ∈ e.source ∧
    e (k.val • y) = jet d.A d.p k.val (e y)
  F : (E 2 × sideDisk) ≃L[ℝ] V
  W : ℂ ≃L[ℂ] d.W
  formula : ∀ x y z, F (x,y,z) = d.v (B.A (0,x)) + (-Complex.I) • d.v (B.A (0,y)) + (W z : V)
  rotation : ∀ (k : d.H) x y z, jet d.A d.p k.val (F (x,y,z)) = F (x,y,(B.e k : ℂ)*z)
  R : ℝ
  Φ : PartialDiffeomorph sideModel 𝓘(ℝ,V) (K2 × sideDisk) X ∞
  tube : P4.IsTube (S1 B) (disk (slice F) e) rot1 0 R Φ
  near : MapsTo (slice F) (Metric.ball 0 R) e.target

theorem RawFree.orbit (q : RawFree d) (g : T) : g • d.p ∈ q.Φ.target := by
  rw [← disk_zero (slice q.F) q.good]
  exact q.tube.orbit ⟨g,rfl⟩

theorem RawSide.orbit (q : RawSide d) (g : T) : g • d.p ∈ q.Φ.target := by
  rw [← disk_zero (slice q.F) q.good]
  exact q.tube.orbit ⟨g,rfl⟩

theorem RawFree.fixed (q : RawFree d) (g : T) {y : X} (hy : y ∈ q.Φ.target) :
    g • y = y ↔ g = 1 := by
  constructor
  · intro h
    have he := q.tube.inverse g y hy
    rw [h] at he
    have h1 : (S0 g).1 * (q.Φ.symm y).1 = (q.Φ.symm y).1 := congrArg Prod.fst he.symm
    exact S0.injective (by rw [map_one]; exact Prod.ext (mul_eq_right.mp h1) rfl)
  · rintro rfl; exact one_smul _ _

theorem RawSide.fixed (q : RawSide d) (g : T) {y : X} (hy : y ∈ q.Φ.target) :
    g • y = y ↔ g = 1 ∨ g ∈ d.H ∧ (q.Φ.symm y).2.2 = 0 := by
  constructor
  · intro h
    have he := q.tube.inverse g y hy
    rw [h] at he
    have h1 : (S1 q.B g).1 * (q.Φ.symm y).1 = (q.Φ.symm y).1 := congrArg Prod.fst he.symm
    have hs := mul_eq_right.mp h1
    have h2 : ((S1 q.B g).2 : ℂ) * (q.Φ.symm y).2.2 = (q.Φ.symm y).2.2 :=
      congrArg (fun z => z.2.2) he.symm
    by_cases hz : (q.Φ.symm y).2.2 = 0
    · exact Or.inr ⟨(side_fst _ _).mp hs,hz⟩
    have h3 := Circle.coe_eq_one.mp (mul_right_cancel₀ hz (h2.trans (one_mul _).symm))
    exact Or.inl ((S1 q.B).injective (by rw [map_one]; exact Prod.ext hs h3))
  · rintro (rfl | ⟨hg,hz⟩)
    · exact one_smul _ _
    have he := q.tube.inverse g y hy
    apply q.Φ.toPartialEquiv.symm.injOn (q.tube.inv g hy) hy
    change q.Φ.symm (g • y) = q.Φ.symm y
    rw [he,P4.modelAct,(side_fst _ _).mpr hg,one_mul,rot1,hz,mul_zero]
    exact Prod.ext rfl (Prod.ext rfl hz.symm)

variable [IsManifold 𝓘(ℝ,V) ∞ X] [CompleteSpace V]
  [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X] [ConnectedSpace X]
  [ContinuousSMul T X] [FaithfulSMul T X]
  (c : AtUnit d b M r)

include c in
theorem rawFree (hr : finrank ℝ d.K = 0) : Nonempty (RawFree d) := by
  obtain ⟨e,he,_⟩ := d.linearized _ b c.adapted c.two c.chart
  have h := (d.actual _ b c.adapted).1
  have hf := d.free h hr
  obtain ⟨F,hF⟩ := d.freeFrame h hr
  obtain ⟨R,Φ,hΦ,hm⟩ := freeTube he c.chart c.two c.translate hf F hF
  exact ⟨⟨hf,e,he,F,hF,R,Φ,hΦ,hm⟩⟩

include c in
theorem rawSide (hr : finrank ℝ d.K = 1) : Nonempty (RawSide d) := by
  obtain ⟨e,he,ha⟩ := d.linearized _ b c.adapted c.two c.chart
  have h := (d.actual _ b c.adapted).1
  obtain ⟨_,_,B,ht⟩ := d.side h hr
  obtain ⟨F,W,hF,rot⟩ := d.sideFrame h hr B ht
  obtain ⟨R,Φ,hΦ,hm⟩ := sideTube he c.chart c.two c.translate B F W hF rot ha
  exact ⟨⟨B,e,he,ha,F,W,hF,rot,R,Φ,hΦ,hm⟩⟩

end Geo.Extend
#print axioms Geo.Extend.rawFree
#print axioms Geo.Extend.rawSide
#print axioms Geo.Extend.RawFree.fixed
#print axioms Geo.Extend.RawSide.fixed
