import Geo.Geometry
import Geo.Hamiltonian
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
variable {Y E' A : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace A]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {i : Y → X} {pr : X → Y} {y : Y} {W : Finset (Z 3)}

structure Output (I : ModelWithCorners ℝ E' A) (i : Y → X) (pr : X → Y)
    (M : X → P6.Dual) (r : X → ℝ) (b : E 3) (W : Finset (Z 3)) : Prop where
  charts : LabeledGerms (M ∘ i) b
  smooth : ∀ y, FrameAt i pr b M r I y
  link : Stratified (M ∘ i) b W
  radial : Radial (M ∘ i) M r pr
  image : insert 0 (range M) = {v | positive W v}
  openMap : IsOpenMap (toImage M)
  fiber : ∀ x, M ⁻¹' {M x} = range (fun g : T => g • x)
  connected : ∀ v ∈ range M, IsConnected (M ⁻¹' {v})
  quotient : ∃ e : MulAction.orbitRel.Quotient T X ≃ₜ ↥(range M),
      ∀ x, e (Quotient.mk (MulAction.orbitRel T X) x) = toImage M x
  products : ∀ y, actives W (M (i y)) = ∅ → Nonempty (Product I (M ∘ i) y)

variable [ContinuousSMul T X]

theorem consume (o : Output I i pr M r b W) :
    M ⁻¹' {0} = ∅ ∧
    ∀ v, positive W v → v ≠ 0 → ∃ x, Reading (M ∘ i) M r pr b W v x ∧
      (actives W v = ∅ → ∃ p : Product I (M ∘ i) (pr x),
        normalizeAt b v ∈ p.O ∧
        ContMDiffOn 𝓘(ℝ,P6.Dual) I ∞ p.sectionMap p.O ∧
        M (i (p.sectionMap (normalizeAt b v))) = normalizeAt b v) := by
  obtain ⟨hz,h⟩ := readOrbit o.link o.radial
  refine ⟨hz,?_⟩
  intro v hv hn
  obtain ⟨x,hx⟩ := h _ hv hn
  refine ⟨x,hx,?_⟩
  intro he
  obtain ⟨p⟩ := o.products (pr x) (hx.active.symm.trans he)
  rw [← hx.normalized]
  exact ⟨p,p.center,p.section_smooth,(p.section_at _ p.center (mem_range_self _)).2⟩

variable [T2Space Y] [ContinuousSMul T Y] [CompactSpace Y] [ConnectedSpace Y]
  [T2Space X] [ConnectedSpace X] [FaithfulSMul T X] [TopologicalSpace.PseudoMetrizableSpace X]

theorem assemble (l : Level i M b) (a : Radial (M ∘ i) M r l.pr)
    (ho : IsOpenMap (fun x => ((⟨r x,a.pos x⟩ : Ioi (0:ℝ)),l.pr x)))
    (unit : ∀ y, r (i y) = 1)
    (fr : ∀ y, FrameAt i l.pr b M r I y) :
    ∃ W, Output I i l.pr M r b W := by
  have right (x) (hx : r x = 1) : i (l.pr x) = x :=
    a.sep _ _ ((unit _).trans hx.symm) (l.left _)
  have h := allLocal l unit right fr
  obtain ⟨W,p,im,_⟩ := cone l a h
  obtain ⟨_,hf,hc,hop,hq⟩ := globalMoment l a ho h
  exact ⟨W,h,fr,p,a,im,hop,hf,hc,hq,fun y => (strata l p fr y).2.2.1⟩

end Geo
#print axioms Geo.assemble
#print axioms Geo.consume
