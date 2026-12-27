import Geo.SingularCorner

/-! Read the side and corner models from the same output on the actual link.
No stabilizer rank or orbit-type chart is an input to these applications. -/
noncomputable section
open P3A P2B P3 Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo.Singular
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
variable {Y E' A : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace A]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {y : Y} {W : Finset (Z 3)}
  {m : Y → P6.Dual} {b : E 3} {n k : Z 3}

variable {X : Type*} [TopologicalSpace X] [MulAction T X]
  {M : X → P6.Dual} {r : X → ℝ} {i : Y → X} {pr : X → Y}

theorem Side.freeProduct (o : Output I i pr M r b W) (s : Side I (M ∘ i) W y n)
    {x : Y} (hx : x ∈ s.f.target \ fixedAxis n Y) :
    Nonempty (Product I (M ∘ i) x) := by
  obtain ⟨fixed,_,_,free,_⟩ := s.overlap o.link hx.1
  exact o.products x (free.mp (fun hz => hx.2 (fixed.mpr hz)))

theorem Corner.freeProduct (o : Output I i pr M r b W) (c : Corner I (M ∘ i) W y n k)
    {x : Y} (hx : x ∈ c.f.target) (h₁ : (c.f.symm x).2.1 ≠ 0)
    (h₂ : (c.f.symm x).2.2 ≠ 0) :
    Nonempty (Product I (M ∘ i) x) :=
  o.products x ((c.overlap o.link hx).1.mpr ⟨h₁,h₂⟩)

variable [T2Space X] [ConnectedSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
  [ContinuousSMul T X] [FaithfulSMul T X] [ContinuousSMul T Y]

theorem models (l : Level i M b) (o : Output I i l.pr M r b W) (y : Y) :
    actives W (M (i y)) = ∅ ∨
    (∃ n, Nonempty (Side I (M ∘ i) W y n)) ∨
    (∃ n k, Nonempty (Corner I (M ∘ i) W y n k)) := by
  obtain ⟨V,ng,ip,ns,st,fd,ch,man,d,hy,⟨c⟩,hi,hp⟩ := o.smooth y
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  rcases c.stabilizer.2.2.2.2 with hr | hr | hr
  · obtain ⟨tr,_,_,_,_,_,_,_,_,_⟩ := freeModel c hr l hy
    exact Or.inl ((o.link.groups y).free.mpr ((l.stab hy).trans tr))
  · exact Or.inr (Or.inl (sideOverlap l o.link c hr hy hi hp))
  · have unit (z : Y) : r (i z) = 1 := by
      have he := congrArg (fun v : P6.Dual => v b) (o.radial.hom (i z))
      change M (i z) b = r (i z) ^ 2 * M (i (l.pr (i z))) b at he
      rw [l.left z,l.unit] at he
      apply (sq_eq_sq₀ (o.radial.pos _).le zero_le_one).mp
      linarith
    have right (x : X) (hx : r x = 1) : i (l.pr x) = x :=
      o.radial.sep _ _ ((unit _).trans hx.symm) (l.left _)
    exact Or.inr (Or.inr (cornerOverlap l o.link c hr hy hi hp unit right))

theorem singularOverlap (l : Level i M b) (o : Output I i l.pr M r b W) (y : Y) :
    (∀ n ∈ W, M (i y) ∈ openSide (range (M ∘ i)) n →
      Nonempty (Side I (M ∘ i) W y n)) ∧
    (M (i y) ∈ (range (M ∘ i)).extremePoints ℝ →
      ∃ n k, Nonempty (Corner I (M ∘ i) W y n k)) := by
  have h := models l o y
  have vertex := o.link.vertices (mem_range_self y)
  change M (i y) ∈ (range (M ∘ i)).extremePoints ℝ ↔
    (actives W (M (i y))).card = 2 at vertex
  rw [vertex]
  constructor
  · intro n hn side
    have he : actives W (M (i y)) = {n} := (o.link.side_iff hn (mem_range_self y)).mp side
    rcases h with h | ⟨k,⟨s⟩⟩ | ⟨j,k,⟨c⟩⟩
    · simp [he] at h
    · have en : k = n := Finset.singleton_inj.mp (s.atCenter.symm.trans he)
      exact en ▸ (show Nonempty (Side I (M ∘ i) W y k) from ⟨s⟩)
    · have bad := congrArg Finset.card (c.atCenter.symm.trans he)
      simp [c.distinct] at bad
  · intro two
    rcases h with h | ⟨k,⟨s⟩⟩ | pair
    · simp [h] at two
    · have hs : actives W (M (i y)) = {k} := s.atCenter
      simp [hs] at two
    · exact pair

#check singularOverlap
#print axioms singularOverlap
#print axioms Side.freeProduct
#print axioms Corner.freeProduct
end Geo.Singular
