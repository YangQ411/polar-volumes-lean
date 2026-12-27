import Geo.RankAll
import LocalLink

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
structure Reps (d : Base X V) (b : E 3) (M : X → P6.Dual) (e : OpenPartialHomeomorph X V) where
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

structure AtUnit (d : Base X V) (b : E 3) (M : X → P6.Dual) (r : X → ℝ) where
  chart : d.A.c d.p = chartAt V d.p
  two : Smooth2 X V
  translate : ∀ g : T, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun y : X => g • y)
  C : X → ConeData V
  radius : ∀ y, (C y).r = r y
  unit : r d.p = 1
  reeb : ∀ y, (C y).b = b
  base : ∀ u, (C d.p).X u (C d.p).x = d.v u
  evaluation : ∀ y u, M y u = (C y).mu u (C y).x
  push : T → X → V →L[ℝ] V
  radial : ∀ g y, push g y ((C y).R (C y).x) = (C (g • y)).R (C (g • y)).x
  commute : ∀ g y u, push g y ((C y).X u (C y).x) = (C (g • y)).X u (C (g • y)).x
  preserve : ∀ g y v w, (C (g • y)).Ω (C (g • y)).x (push g y v) (push g y w) =
    (C y).Ω (C y).x v w
  tensors : ∀ e, Good d.p e → Reps d b M e
  origin : ∀ y, (C y).x = d.A.c y y
  curve : ∀ y u, (C y).γ u =ᶠ[𝓝 0] fun t => d.A.c y (P2B.orbit u t • y)
  derivative : ∀ g y, push g y =
    fderiv ℝ (fun v => d.A.c (g • y) (g • (d.A.c y).symm v)) (d.A.c y y)
  transport : ∀ (e : OpenPartialHomeomorph X V) he x hx,
    let y := e.symm x
    let D := fderiv ℝ (e ∘ (d.A.c y).symm) (d.A.c y y)
    let A := (tensors e he).data x hx
    A.r = r y ∧ A.R x = D ((C y).R (C y).x) ∧
    (∀ u, A.X u x = D ((C y).X u (C y).x)) ∧
    (∀ v, A.J (D v) = D ((C y).J v)) ∧ ∀ v w, A.G (D v) (D w) = (C y).G v w

  adapted : d.Adapted (C d.p) b

variable (c : AtUnit d b M r)
include c in
theorem AtUnit.invariance (g : T) (y : X) : M (g • y) = M y := by
  ext u
  rw [c.evaluation,c.evaluation,ConeData.mu,ConeData.mu,← c.radial,← c.commute,c.preserve]

include c in
theorem AtUnit.level (y : X) : M y b = r y ^ 2 / 2 := by
  have h := ((c.C y).localMoment b b).2.1
  rwa [c.reeb,c.radius,← c.evaluation] at h


def Reps.pilot (q : Reps d b M e) (hr : finrank ℝ d.K = 2) :
    P3.Fields (d.point hr) b M e :=
  ⟨q.data,q.form,q.smooth,q.primitive,q.point,q.reeb,q.omega,q.unit,q.complex,
    q.base,q.action,q.eval⟩

def AtUnit.pilot (hr : finrank ℝ d.K = 2) : P3.Intrinsic (d.point hr) b M r :=
  ⟨c.chart,c.two,c.translate,c.C,c.radius,c.unit,c.reeb,c.base,c.evaluation,
    c.push,c.radial,c.commute,c.preserve,fun e he => (c.tensors e he).pilot hr,
    c.origin,c.curve,c.derivative,c.transport⟩

variable [T2Space X] [ConnectedSpace X] [ContinuousSMul T X] [FaithfulSMul T X]
include c in
theorem AtUnit.stabilizer :
    ConnectedSpace d.H ∧ d.isotropic ∧ d.v b ≠ 0 ∧
    finrank ℝ (LinearMap.range d.v) + finrank ℝ d.K = 3 ∧
    (finrank ℝ d.K = 0 ∨ finrank ℝ d.K = 1 ∨ finrank ℝ d.K = 2) :=
  ⟨d.connected _ b c.adapted,(d.actual _ b c.adapted).1,(d.actual _ b c.adapted).2,
    d.classified _ b c.adapted⟩

include c in
theorem AtUnit.level_zero (u : E 3) (h : u ∈ d.K) : M d.p u = 0 := by
  rw [c.evaluation,ConeData.mu,c.base,show d.v u = 0 from h,map_zero,mul_zero]

theorem Reps.localDerivative (q : Reps d b M e) {v : V} (hv : v ∈ e.target) (u : E 3) :
    HasFDerivAt (fun w => M (e.symm w) u)
      (-q.form v ((q.data v hv).X u v)) v := by
  have h := ((q.data v hv).localMoment u u).2.2.1
  rw [q.point,q.omega] at h
  exact h.congr_of_eventuallyEq (q.eval v hv u).symm

end Geo
#print axioms Geo.AtUnit.pilot
#print axioms Geo.AtUnit.stabilizer
#print axioms Geo.Reps.localDerivative
