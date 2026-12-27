import Geo.Atlas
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

theorem hamiltonian (c : AtUnit d b M r)
    (germ : ∀ y u, (c.C y).mu u =ᶠ[𝓝 (c.C y).x] fun z => M ((d.A.c y).symm z) u)
    (smooth : ∀ y, ContDiffAt ℝ ∞ (M ∘ (d.A.c y).symm) (c.C y).x)
    (unit : ∀ y, r (i y) = 1)
    (scale : ∀ x u, (c.C x).eta ((c.C x).X u (c.C x).x) =
      (c.C (i (pr x))).eta ((c.C (i (pr x))).X u (c.C (i (pr x))).x)) :
    (∀ g : T, ∀ x, M (g • x) = M x) ∧
    (∀ x, M x b = r x^2/2) ∧ (∀ y, M (i y) b = 1/2) ∧
    (∀ x, M x = r x^2 • M (i (pr x))) ∧
    ∀ y, let C := c.C y
         ContDiffAt ℝ ∞ (M ∘ (d.A.c y).symm) C.x ∧
         (∃ B : V →L[ℝ] V →L[ℝ] ℝ, HasFDerivAt (liouville C.Ω C.R) B C.x ∧
            ∀ v w, B v w - B w v = C.Ω C.x v w) ∧
         ∀ u w, let f := fun z => M ((d.A.c y).symm z) u
                M y u = r y^2/2 * C.eta (C.X u C.x) ∧
                HasFDerivAt f (-C.Ω C.x (C.X u C.x)) C.x ∧
                (∀ v, fderiv ℝ f C.x v = C.G (-C.J (C.X u C.x)) v) ∧
                C.Ω C.x (C.X u C.x) (C.X w C.x) = 0 := by
  have law (x u) : M x u = r x^2/2 * (c.C x).eta ((c.C x).X u (c.C x).x) := by
    rw [c.evaluation,((c.C x).localMoment u u).1,c.radius]
  refine ⟨c.invariance,c.level,fun y => by rw [c.level,unit,one_pow],?_,?_⟩
  · intro x
    ext u
    rw [smul_apply,smul_eq_mul,law x,law (i (pr x)),unit,scale x]
    ring
  · intro y
    refine ⟨smooth y,(c.C y).primitive,?_⟩
    intro u w
    obtain ⟨_,_,hd,hg,_,ho⟩ := (c.C y).localMoment u w
    refine ⟨law y u,hd.congr_of_eventuallyEq (germ y u).symm,?_,ho⟩
    intro v
    rw [(germ y u).symm.fderiv_eq]
    exact hg v
end Geo
#print axioms Geo.hamiltonian
