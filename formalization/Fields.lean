import Disk
open P3A P2B P4 P6 Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace P3
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]

structure Fields (d : Point X V) (b : E 3) (M : X → P6.Dual) (e : OpenPartialHomeomorph X V) where
  data : ∀ x ∈ e.target, ConeData V
  form : V → V →L[ℝ] V →L[ℝ] ℝ
  smooth : ContDiffOn ℝ ∞ form e.target
  primitive : ∀ u, ContDiffOn ℝ ∞ (fun x => M (e.symm x) u) e.target
  point : ∀ x hx, (data x hx).x = x
  reeb : ∀ x hx, (data x hx).b = b
  omega : ∀ x hx, (data x hx).Ω x = form x
  unit : ∀ h, (data 0 h).r = 1
  complex : ∀ h v, (data 0 h).J v = Complex.I • v
  base : ∀ h u, (data 0 h).X u 0 = d.v u
  action : ∀ x hx u, (data x hx).γ u =ᶠ[𝓝 0] fun t => e (P2B.orbit u t • e.symm x)
  eval : ∀ x hx u, (data x hx).mu u =ᶠ[𝓝 x] fun y => M (e.symm y) u

structure Geometry (d : Point X V) (b : E 3) (M : X → P6.Dual) where
  chart : d.A.c d.p = chartAt V d.p
  two : Smooth2 X V
  translate : ∀ g : T, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun y : X => g • y)
  invariant : ∀ g : T, ∀ y, M (g • y) = M y
  tensors : ∀ e, Good d.p e → Fields d b M e
  initial : ConeData V
  reeb : initial.b = b
  base : ∀ u, initial.X u initial.x = d.v u
  evaluation : ∀ u, M d.p u = initial.mu u initial.x
  unit : initial.r = 1
variable {d : Point X V} {b : E 3} {M : X → P6.Dual} {e : OpenPartialHomeomorph X V}

theorem Geometry.start (g : Geometry d b M) : M d.p b = 1/2 ∧ d.v b ≠ 0 := by
  have h := (g.initial.localMoment b b).2.1
  rw [g.reeb,g.unit,one_pow,← g.evaluation] at h
  refine ⟨h,fun h0 => ?_⟩
  rw [g.evaluation,ConeData.mu,g.base,h0,map_zero] at h
  norm_num at h

def gen (a : Frame d b) (i : Bool) := ivec (a.B.U (0,coordZ (if i then 0 else 1)))
theorem dlin (a : Frame d b) (v : D) : HasFDerivAt (lin a) a.L v := by
  exact a.L.hasFDerivAt.comp v ((hasFDerivAt_id _).sub_const _)
theorem Fields.dmu (q : Fields d b M e) (a : Frame d b) (u : E 3) {v : D}
    (h : lin a v ∈ e.target) :
    HasFDerivAt (fun w => M (disk a e w) u)
      ((-q.form (lin a v) ((q.data _ h).X u (lin a v))).comp a.L) v := by
  have hf := ((q.data _ h).localMoment u u).2.2.1
  rw [q.point,q.omega] at hf
  exact (hf.congr_of_eventuallyEq (q.eval _ h u).symm).comp v (dlin a v)
end P3
