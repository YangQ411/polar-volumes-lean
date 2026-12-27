import Results.HGlobalWitness
import Results.GeneralRank
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open Section (level Data localChart project ChartDensity omitted)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical Manifold
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 420000

variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P : Patch v) (a : U) (e : Coord ≃L[ℝ] Domain)



open Dynamics

def principal : Set (level c.choose) := {l | face l.val = ∅}

include cov in
theorem principal_open (hv : ∀ k, (v k).2.2 = 1) :
    IsOpen (principal c) :=
  (open_orbit cov hv).preimage continuous_subtype_val

include cov in
theorem principal_dense : Dense (principal c) := by
  intro l
  let d := Section.potential_data cov c
  have ht := mem_closure_image (Section.project_cont d).continuousAt (dense_orbit cov l.val)
  rw [Section.project_level d l] at ht
  refine closure_mono ?_ ht
  rintro _ ⟨x,hx,rfl⟩
  exact ((classify cov x (project d x).val).mp
    ⟨_,uniformize_torus (radialLog z (-Section.time c.choose x)),rfl⟩).symm.trans hx

def evaluate (l : level c.choose) (a : Reduction.T) : level c.choose :=
  action c.choose c.choose_spec.2.1 a l

theorem eval_cont (l : level c.choose) : Continuous (evaluate c l) :=
  (action c.choose c.choose_spec.2.1).continuous.eval_const l

include cov in
theorem principal_free {σ : Reduction.Splitting v} (h : EquivariantBridge σ)
    (l : level c.choose) (hl : l ∈ principal c) : Function.Injective (evaluate c l) := by
  intro t u e
  obtain ⟨_,_,_,_,_,_,faith⟩ := h
  apply faith
  intro x
  apply Subtype.ext
  funext m
  have hn : l.val.val m ≠ 0 := by
    rw [Ne,vanishes_iff cov,show face l.val = ∅ from hl]
    simp
  have he : chi t m.val * l.val.val m = chi u m.val * l.val.val m :=
    congrArg (fun y : level c.choose => y.val.val m) e
  exact congrArg (fun w => w * x.val m) (mul_right_cancel₀ hn he)

def rayCircle (i : ι) (t : UnitAddCircle) : Reduction.T :=
  fun k => Reduction.rays v i k • t

theorem ray_fixes (hv : ∀ k, (v k).2.2 = 1)
    (l : level c.choose) (i : ι) (hi : i ∈ face l.val) :
    Function.Injective (rayCircle (v:=v) i) ∧ ∀ t, evaluate c l (rayCircle (v:=v) i t) = l := by
  constructor
  · intro a b h
    simpa [rayCircle,Reduction.rays,hv] using congrFun h 2
  intro t
  apply Subtype.ext
  apply Subtype.ext
  funext m
  change chi (rayCircle (v:=v) i t) m.val * l.val.val m = l.val.val m
  by_cases hm : l.val.val m = 0
  · rw [hm,mul_zero]
  have he := hi m hm
  unfold Toric.ev at he
  simp [chi,rayCircle,Reduction.rays,← mul_smul,← add_smul,
    mul_comm m.val.1,mul_comm m.val.2.1,mul_comm m.val.2.2,he]

end PolarVolumes.Analytic.LinkIntegral
