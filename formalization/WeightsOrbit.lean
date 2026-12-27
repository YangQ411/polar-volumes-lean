import Isotropy
import WeightsSystem
import Mathlib.Analysis.Calculus.Deriv.Shift

noncomputable section
open Real Module Submodule P2B P3 Filter Topology
namespace P3A

variable {X V : Type*} [TopologicalSpace X] [T2Space X]
  [MulAction T X] [ContinuousSMul T X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (A : Atlas T X V) (p : X)

/-- At a point of zero velocity the entire one-parameter subgroup fixes the point.
Regularity is needed only near the identity action at this point. -/
theorem zeroSpeed (v : E 3)
    (vel : HasDerivAt (fun t => A.c p (orbit v t • p)) 0 0) :
    ∀ t, orbit v t • p = p := by
  let c := A.c p
  let f := fun t => c (orbit v t • p)
  have cp : p ∈ c.source := A.mem p
  have start : orbit v 0 = 1 := by funext i; simp [orbit]
  have add (t s) : orbit v (t+s) = orbit v t * orbit v s := by
    funext i
    simp [orbit,add_mul,Circle.exp_add]
  have co : Continuous (orbit v) :=
    continuous_pi fun j => Circle.exp.continuous.comp (by fun_prop)
  have mem : ∀ᶠ t in 𝓝 (0:ℝ), orbit v t • p ∈ c.source :=
    (co.smul continuous_const).continuousAt (c.open_source.mem_nhds (by simpa [start]))
  have dr : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (loc c (orbit v t)) (f 0) := by
    have ct : Tendsto (fun t => (c p,orbit v t)) (𝓝 (0 : ℝ)) (𝓝 (c p,1)) := by
      rw [← start]
      exact (continuous_const.prodMk co).continuousAt
    have h := ct.eventually (A.diff p 1 (one_smul _ _))
    simpa [f,start,c] using h
  have zd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f 0 t := by
    filter_upwards [dr] with t ht
    have d := ht.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (show HasDerivAt f 0 0 from vel)
    rw [map_zero] at d
    have shift : HasDerivAt (fun s => f (t+s)) 0 0 := by
      apply d.congr_of_eventuallyEq
      filter_upwards [mem] with s hs
      simp only [f, add, mul_smul, Function.comp_apply, loc, c.left_inv hs]
    have shift' : HasDerivAt (fun s => f (t+s)) 0 (t-t) := by simpa using shift
    simpa using shift'.comp_sub_const t t
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp zd
  have localfix : ∀ᶠ t in 𝓝 (0 : ℝ), orbit v t • p = p := by
    filter_upwards [mem,Metric.ball_mem_nhds (0 : ℝ) hr] with t ht hb
    apply c.injOn ht cp
    have eq : f t = f 0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball _ _).isPreconnected
      (fun s hs => (ball hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (ball hs).deriv) hb (Metric.mem_ball_self hr)
    simpa [f,start] using eq
  let K := {t : ℝ | orbit v t • p = p}
  have hcl : IsClosed K := isClosed_eq (co.smul continuous_const) continuous_const
  have hop : IsOpen K := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have ct : Tendsto (fun s => s-t) (𝓝 t) (𝓝 0) := by
      have h : Tendsto (fun s => s-t) (𝓝 t) (𝓝 (t-t)) := (continuous_id.sub continuous_const).continuousAt
      rwa [sub_self] at h
    filter_upwards [ct.eventually localfix] with s hs
    change orbit v s • p = p
    rw [← sub_add_cancel s t, add, mul_smul, show orbit v t • p = p from ht,hs]
  have all := IsClopen.eq_univ ⟨hcl,hop⟩ (show K.Nonempty from ⟨0, by simp [K,start]⟩)
  exact fun t => show t ∈ K by rw [all]; trivial

#check zeroSpeed
#print axioms zeroSpeed
end P3A