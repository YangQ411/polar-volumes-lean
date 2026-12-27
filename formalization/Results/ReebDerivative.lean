import Results.CompactCone
import Results.FlowTransfer

noncomputable section
namespace PolarVolumes.Analytic.Patch
open Area Transfer Moment Comparison Flow ConeHessian Set Filter
open PentagonToric (Vec)
open scoped ContDiff Topology Real

variable {ι : Type} [Fintype ι] {v : ι → Vec} (P : Patch v)
def angular (z : Plane) (s : ℝ) := twist (flow (direction z) (turns s)) (v := v)

def eulerField (z : Plane) (a : W) : W :=
  fun i => ((frequency (direction z) (P.weights i) : ℝ) : ℂ) * a i

theorem radial_multiplier (z : Plane) (s : ℝ) (m : Vec) :
    χ (uniformize (radialLog z s)) m =
      Complex.exp ((s:ℂ) * (frequency (direction z) m : ℂ)) := by
  simp only [χ,radial_formula,Complex.ofReal_exp,← Complex.exp_int_mul,← Complex.exp_add]
  congr 1
  simp only [frequency]
  push_cast
  ring

theorem angular_multiplier (z : Plane) (s : ℝ) (m : Vec) :
    χ (compact (flow (direction z) (turns s))) m =
      Complex.exp ((s:ℂ) * (frequency (direction z) m * Complex.I)) := by
  rw [compact_χ,Transfer.phase]

omit [Fintype ι] in
theorem radial_chart_derivative (z : Plane) (a : W) :
    HasDerivAt (fun s : ℝ => P.diagonal (uniformize (radialLog z s)) a)
      (P.eulerField z a) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [diagonal,radial_multiplier,eulerField]
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  simpa using ((h.mul_const ((frequency (direction z) (P.weights i) : ℝ) : ℂ)).cexp.mul_const (a i))

omit [Fintype ι] in
theorem angular_chart_derivative (z : Plane) (a : W) :
    HasDerivAt (fun s : ℝ => P.diagonal (compact (flow (direction z) (turns s))) a)
      (Complex.I • P.eulerField z a) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simp only [diagonal,angular_multiplier,eulerField,Pi.smul_apply,smul_eq_mul]
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  convert (h.mul_const ((frequency (direction z) (P.weights i) : ℂ)*Complex.I)).cexp.mul_const (a i) using 1
  simp
  ring

omit [Fintype ι] in
theorem radial_origin (z : Plane) (a : W) : P.diagonal (uniformize (radialLog z 0)) a = a := by
  ext i
  simp [diagonal,radial_multiplier]

omit [Fintype ι] in
theorem angular_origin (z : Plane) (a : W) :
    P.diagonal (compact (flow (direction z) (turns 0))) a = a := by
  ext i
  simp [diagonal,angular_multiplier]

theorem radial_velocity (z : Plane) (x : target v) (hx : x ∈ P.source) :
    HasDerivAt (fun s : ℝ => P.read (radial z s x)) (P.eulerField z (P.read x)) 0 := by
  simp only [radial,P.read_act _ x hx]
  exact P.radial_chart_derivative z _

theorem angular_velocity (z : Plane) (x : target v) (hx : x ∈ P.source) :
    HasDerivAt (fun s : ℝ => P.read (angular z s x)) (Complex.I • P.eulerField z (P.read x)) 0 := by
  simp only [angular,← compact_act,P.read_act _ x hx]
  exact P.angular_chart_derivative z _

theorem radial_df (z : Plane) (Φ : target v → ℝ)
    (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) a)
    (scale : ∀ s x, Φ (radial z s x) = Real.exp (2*s)*Φ x)
    (a : W) (ha : a ∈ cylinder) :
    fderiv ℝ (Φ ∘ P.write) a (P.eulerField z a) = 2*(Φ ∘ P.write) a := by
  have h := ((hs a ha).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (P.radial_chart_derivative z a) (P.radial_origin z a).symm
  have e (s : ℝ) : Φ (P.write (P.diagonal (uniformize (radialLog z s)) a)) =
      Real.exp (2*s)*Φ (P.write a) := by
    rw [P.write_diagonal (uniformize_torus _) ha]
    exact scale s _
  simp only [Function.comp_def,e] at h
  simpa [Function.comp_def] using h.unique ((((hasDerivAt_id' (0:ℝ)).const_mul 2).exp).mul_const (Φ (P.write a)))

theorem angular_df (z : Plane) (Φ : target v → ℝ)
    (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) a)
    (inv : ∀ t : Reduction.T, ∀ x, Φ (twist t x) = Φ x)
    (a : W) (ha : a ∈ cylinder) :
    fderiv ℝ (Φ ∘ P.write) a (Complex.I • P.eulerField z a) = 0 := by
  have h := ((hs a ha).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (P.angular_chart_derivative z a) (P.angular_origin z a).symm
  simp only [Function.comp_def,P.write_diagonal (compact_torus _) ha,compact_act,inv] at h
  exact h.unique (hasDerivAt_const _ _)

omit [Fintype ι] in
theorem character_ode (z : Plane) (x : target v) (m : Toric.lattice v) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (angular z t x).val m)
      ((angular z s x).val m * (frequency (direction z) m.val * Complex.I)) s := by
  have g (t : ℝ) : (angular z t x).val m =
      Complex.exp ((t:ℂ) * (frequency (direction z) m.val * Complex.I)) * x.val m := by
    rw [angular,← compact_act]
    exact congrArg (· * x.val m) (angular_multiplier z t _)
  simp only [g]
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  convert (h.mul_const ((frequency (direction z) m.val:ℂ)*Complex.I)).cexp.mul_const (x.val m) using 1
  ring

#print axioms radial_df
#print axioms angular_df
#print axioms character_ode
end PolarVolumes.Analytic.Patch
