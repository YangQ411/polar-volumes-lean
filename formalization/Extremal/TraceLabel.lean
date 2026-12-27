import Geo.TransportAlign
noncomputable section
open P3A P2B P3 Set Filter Topology Module
open scoped Manifold ContDiff
namespace Extremal
open Geo
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
variable {d : Base X V} {b : E 3} {M : X → P6.Dual} {r : X → ℝ} {e : OpenPartialHomeomorph X V}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
variable [IsManifold 𝓘(ℝ,V) ∞ X] [CompleteSpace V] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] [ConnectedSpace X]
  [ContinuousSMul T X] [FaithfulSMul T X] {Y : Type*} [TopologicalSpace Y]
  [MulAction T Y] [ContinuousSMul T Y] {i : Y → X} {y : Y}

open Extend

/-- Retain the actual normal frame in the III-B side model construction.
This specializes Geo.sideModel (Geo/Side.lean) before existential elimination. -/
theorem frame_label (c : AtUnit d b M r) (u : RawSide d) (a : Level i M b)
    (hy : d.p = i y) :
    ∃ q : Germ (M ∘ i) b y, q.W = {u.B.U (1,0)} := by
  obtain ⟨j⟩ := plane u (c.tensors _ u.good) u.tube.pos
  obtain ⟨ρ,hρ,le,f,sm,pos,fac⟩ := Single.normalize u.tube.pos j
  obtain ⟨σ,R,Φ,hσ,h,read⟩ := sideNormal c u hρ le f sm pos fac
  have eq : sideChange u M f 0 = (along u.B (M (i y)),0) := by
    rw [side_center]
    change (along u.B (M (disk (Extend.slice u.F) u.e 0)),(0:ℂ)) = _
    rw [Extend.disk_zero _ u.good,hy]
  rw [eq] at hσ h
  let n := u.B.U (1,0)
  have hz : M (i y) (ivec n) = 0 := by rw [←hy]; exact c.level_zero _ u.B.member
  have nr : ∀ x ∈ Φ.source, along u.B (M (Φ x)) = x.2.1 ∧ M (Φ x) (ivec n) = ‖x.2.2‖^2/2 := read
  let ray := fun v : P6.Dual => (along u.B v,(Real.sqrt (2 * v (ivec n)) : ℂ))
  have ct : Continuous ray := (along_cont _).prodMk (by fun_prop)
  have he : ray (M (i y)) = (along u.B (M (i y)),(0:ℂ)) := by simp [ray,hz]
  have hg := tubeGerm a h (hσ.trans hy) {n}
    (by intro m hm; rw [Finset.mem_singleton.mp hm]; exact ⟨u.B.primitive,hz,rfl⟩)
    (by
      intro x hx m hm
      rw [Finset.mem_singleton.mp hm,(nr _ hx).2]
      positivity)
    (by
      intro x hx z hzz heq
      have h1 := (nr _ hx).1.symm.trans ((congrArg (along u.B) heq).trans (nr _ hzz).1)
      have h2 : P6.energy x.2.2 = P6.energy z.2.2 :=
        (nr _ hx).2.symm.trans ((congrArg (fun v : P6.Dual => v (ivec n)) heq).trans (nr _ hzz).2)
      obtain ⟨t,ht⟩ := P6.rotate h2
      exact ⟨t,Prod.ext h1 ht⟩)
    ray ct he (by
      intro v hv hx
      apply along_ext u.B (nr _ hx).1
      exact (nr _ hx).2.trans (P6.energy_root (hv n (Finset.mem_singleton_self _))))
  obtain ⟨q,hq,hu⟩ := hg
  exact ⟨q,hq⟩


variable {E' A' : Type*} [TopologicalSpace A'] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [ChartedSpace A' Y] {I : ModelWithCorners ℝ E' A'} {n : Z 3}

theorem frame_of_single (c : AtUnit d b M r) (a : Level i M b) (hy : d.p = i y)
    (unit : ∀ y, r (i y) = 1) (right : ∀ x, r x = 1 → i (a.pr x) = x)
    (hi : ContMDiff I 𝓘(ℝ,V) ∞ i) (hp : ContMDiff 𝓘(ℝ,V) I ∞ a.pr)
    (hl : ∀ q : Germ (M ∘ i) b y, q.W = {n}) :
    ∃ u : RawSide d, u.B.U (1,0) = n := by
  rcases c.stabilizer.2.2.2.2 with hr | hr | hr
  · obtain ⟨_,_,_,_,q,_,_,_,hw,_⟩ := freeModel c hr a hy
    rw [hl q] at hw
    exact False.elim ((Finset.singleton_ne_empty _) hw)
  · obtain ⟨u⟩ := rawSide c hr
    obtain ⟨q,hq⟩ := frame_label c u a hy
    exact ⟨u,Finset.singleton_injective (hq.symm.trans (hl q))⟩
  · obtain ⟨B,_,_,_,q,_,_,_,_,_,_,hw,_⟩ :=
      cornerModel c hr i a.pr hi hp a.left unit right a.compat
    have he : a.pr d.p = y := by rw [hy,a.left y]
    have h' : ∀ q : Germ (M ∘ i) b (a.pr d.p), q.W = {n} := he.symm ▸ hl
    have f (k : Fin 2) : B.U (0,coordZ k) = n := by
      apply Finset.mem_singleton.mp
      rw [← h' q,hw]
      fin_cases k <;> simp
    exact False.elim (axes_ne B.U ((f 0).trans (f 1).symm))

theorem isolated_label {W : Finset (Z 3)} {m : Y → P6.Dual} (p : Polyhedral m b W) (hn : n ∈ W) :
    ∃ y, ∀ q : Germ m b y, q.W = {n} := by
  obtain ⟨_,⟨y,rfl⟩,h0,hp,_⟩ := p.irredundant n hn
  refine ⟨y,fun q => Finset.ext fun k => ?_⟩
  rw [p.active y q k,Finset.mem_singleton]
  constructor
  · rintro ⟨hk,hz⟩
    by_contra ne
    exact (hp k (Finset.mem_erase.mpr ⟨ne,hk⟩)).ne' hz
  · rintro rfl
    exact ⟨hn,h0⟩

end Extremal
