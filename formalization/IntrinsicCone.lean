import Fields
open P3A P2B P4 P6 Set Filter Topology
open scoped Manifold ContDiff
noncomputable section
namespace P3
variable {X V : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V] [ChartedSpace V X]
variable {d : Point X V} {b : E 3} {M : X → P6.Dual} {e : OpenPartialHomeomorph X V}

/-- Local assumptions on the positive cone, with the lifted action.
The metric, form, parallelism, orbit germs and compatibility of J are
expressed in real coordinates. No equivariant chart is part of the data. -/
structure Intrinsic (d : Point X V) (b : E 3) (M : X → P6.Dual) (r : X → ℝ) where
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
  tensors : ∀ e, Good d.p e → Fields d b M e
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

variable {r : X → ℝ} (c : Intrinsic d b M r)

include c in
theorem Intrinsic.invariance (g : T) (y : X) : M (g • y) = M y := by
  ext u
  rw [c.evaluation,c.evaluation,ConeData.mu,ConeData.mu,← c.radial,← c.commute,c.preserve]

include c in
theorem Intrinsic.level (y : X) : M y b = r y ^ 2 / 2 := by
  have h := ((c.C y).localMoment b b).2.1
  rwa [c.reeb,c.radius,← c.evaluation] at h

def Intrinsic.geometry : Geometry d b M :=
  ⟨c.chart,c.two,c.translate,c.invariance,c.tensors,c.C d.p,c.reeb d.p,c.base,
    c.evaluation d.p,(c.radius _).trans c.unit⟩

#print axioms Intrinsic.geometry
end P3
