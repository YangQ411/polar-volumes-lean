import Geo.Corner
import Geo.Free
import Geo.Side
import Geo.GlobalStrata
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

variable [ConnectedSpace X] [T2Space X] [ContinuousSMul T X] [FaithfulSMul T X]

theorem ranks (c : AtUnit d b M r) :
    ConnectedSpace d.H ∧ CompactSpace d.H ∧ d.isotropic ∧ d.v b ≠ 0 ∧
    (∀ u, u ∈ d.K ↔ ∀ t : ℝ, P2B.orbit u t ∈ d.H) ∧
    finrank ℝ (LinearMap.range d.v) + finrank ℝ d.K = 3 ∧
    (finrank ℝ d.K = 0 ∨ finrank ℝ d.K = 1 ∨ finrank ℝ d.K = 2) ∧
    finrank ℂ d.W = finrank ℝ d.K ∧
    ∃ D : d.H → d.W ≃ₗᵢ[ℂ] d.W,
      (∀ h x, (D h x : V) = jet d.A d.p h.val x) ∧
      (∀ h k x, D (h*k) x = D h (D k x)) ∧
      (∀ x, Continuous (fun h => D h x)) ∧
      (∀ h, (∀ x, D h x = x) → h = 1) := by
  obtain ⟨hc,hi,hb,hd,hr⟩ := c.stabilizer
  exact ⟨hc,isCompact_iff_compactSpace.mp (compactStab (G:=T) d.p),hi,hb,
    d.infinitesimal,hd,hr,d.transverse_dim hi,d.transverse⟩

variable {Y E' A : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace A]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {i : Y → X} {pr : X → Y} {y : Y}

def FrameAt (i : Y → X) (pr : X → Y) (b : E 3) (M : X → P6.Dual) (r : X → ℝ)
    (I : ModelWithCorners ℝ E' A) (y : Y) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : NormedSpace ℝ V) (_ : IsScalarTower ℝ ℂ V) (_ : FiniteDimensional ℂ V)
    (_ : ChartedSpace V X) (_ : IsManifold 𝓘(ℝ,V) ∞ X) (d : Base X V),
    d.p = i y ∧ Nonempty (AtUnit d b M r) ∧
    ContMDiff I 𝓘(ℝ,V) ∞ i ∧ ContMDiff 𝓘(ℝ,V) I ∞ pr

variable [ContinuousSMul T Y] [TopologicalSpace.PseudoMetrizableSpace X]

theorem Level.stab (l : Level i M b) (hy : d.p = i y) :
    MulAction.stabilizer T y = d.H := by
  unfold Base.H
  rw [hy]
  ext g
  change g • y = y ↔ g • i y = i y
  rw [← l.compat,l.left.injective.eq_iff]

theorem allLocal (l : Level i M b) (unit : ∀ y, r (i y) = 1)
    (right : ∀ x, r x = 1 → i (l.pr x) = x)
    (adapted : ∀ y, FrameAt i l.pr b M r I y) : LabeledGerms (M ∘ i) b := by
  intro z
  obtain ⟨W,g,j,n,t,fd,ch,man,D,hy,⟨c⟩,hi,hp⟩ := adapted z
  letI : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hs := l.stab (d := D) hy
  rcases c.stabilizer.2.2.2.2 with hr | hr | hr
  · obtain ⟨tr,σ,R,Φ,q,_,_,_,hw,_⟩ := freeModel c hr l hy
    exact ⟨q,Or.inl ⟨hw,hs.trans tr⟩⟩
  · obtain ⟨B,σ,R,Φ,q,_,_,_,hw,_⟩ := sideModel c hr l hy
    refine ⟨q,?_⟩
    rw [hs]
    exact Or.inr (Or.inl ⟨_,B,hw⟩)
  · obtain ⟨B,δ,f,j',q,_,_,_,_,_,_,hw,_⟩ :=
      cornerModel c hr i l.pr hi hp l.left unit right l.compat
    have he : l.pr D.p = z := by rw [hy,l.left z]
    have hq : ∃ q' : Germ (M ∘ i) b (l.pr D.p), OrbitLabels D.H q'.W :=
      ⟨q,Or.inr (Or.inr ⟨_,B,hw⟩)⟩
    rw [he,← hs] at hq
    exact hq
end Geo
#print axioms Geo.ranks
#print axioms Geo.allLocal
