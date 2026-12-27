import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

noncomputable section
namespace PolarVolumes.Stereo
open Set
open scoped ContDiff

def X (t : ℝ) := (1-t^2)/(1+t^2)
def Y (t : ℝ) := 2*t/(1+t^2)

theorem denom (t : ℝ) : 1+t^2 ≠ 0 := by positivity

theorem norm_eq (t : ℝ) : X t * X t + Y t * Y t = 1 := by
  have h := denom t
  unfold X Y
  field_simp
  ring

def point (t : ℝ) : Circle :=
  ⟨⟨X t,Y t⟩,by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.norm_def,Complex.normSq_apply]
    change Real.sqrt (X t * X t + Y t * Y t) = 1
    rw [norm_eq,Real.sqrt_one]⟩

def readPoint (z : Circle) : ℝ := (z : ℂ).im / (1 + (z : ℂ).re)

theorem point_domain (t : ℝ) : 1 + (point t : ℂ).re ≠ 0 := by
  change 1 + X t ≠ 0
  have h := denom t
  unfold X
  field_simp
  exact div_ne_zero (by linarith) h

theorem read_point (t : ℝ) : readPoint (point t) = t := by
  have h : 1 + X t ≠ 0 := point_domain t
  change Y t / (1 + X t) = t
  rw [div_eq_iff h]
  have := denom t
  unfold X Y
  field_simp
  ring

theorem point_read (z : Circle) (h : 1 + (z : ℂ).re ≠ 0) : point (readPoint z) = z := by
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,Circle.norm_coe,one_pow]
  have he : 1 + readPoint z ^ 2 = 2 / (1 + (z : ℂ).re) := by
    unfold readPoint
    field_simp
    nlinarith
  apply Subtype.ext
  apply Complex.ext
  · change X (readPoint z) = _
    unfold X
    rw [he]
    unfold readPoint
    field_simp
    nlinarith
  · change Y (readPoint z) = _
    unfold Y
    rw [he]
    unfold readPoint
    field_simp

theorem point_smooth : ContDiff ℝ ∞ (fun t : ℝ => (point t : ℂ)) := by
  have hx : ContDiff ℝ ∞ X := by unfold X; fun_prop (disch := exact denom)
  have hy : ContDiff ℝ ∞ Y := by unfold Y; fun_prop (disch := exact denom)
  change ContDiff ℝ ∞ (fun t => Complex.mk (X t) (Y t))
  simp only [Complex.mk_eq_add_mul_I]
  exact (Complex.ofRealCLM.contDiff.comp hx).add
    ((Complex.ofRealCLM.contDiff.comp hy).mul contDiff_const)

def turn (a b : UnitAddCircle) : Circle :=
  (AddCircle.toCircle a)⁻¹ * AddCircle.toCircle b

def lift (a : UnitAddCircle) (t : ℝ) : UnitAddCircle :=
  (AddCircle.homeomorphCircle one_ne_zero).symm (AddCircle.toCircle a * point t)

theorem lift_circle (a : UnitAddCircle) (t : ℝ) :
    AddCircle.toCircle (lift a t) = AddCircle.toCircle a * point t := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero (lift a t)]
  exact Homeomorph.apply_symm_apply _ _

theorem turn_lift (a : UnitAddCircle) (t : ℝ) :
    turn a (lift a t) = point t := by
  rw [turn,lift_circle,inv_mul_cancel_left]

theorem turn_cont (a : UnitAddCircle) : Continuous fun b => (turn a b : ℂ) :=
  continuous_subtype_val.comp (continuous_const.mul AddCircle.continuous_toCircle)

theorem lift_cont (a : UnitAddCircle) : Continuous (lift a) := by
  have h : Continuous point := continuous_induced_rng.mpr point_smooth.continuous
  exact (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
    (continuous_const.mul h)

/-- Stereographic chart centered at a and excluding the opposite point. -/
def chart (a : UnitAddCircle) : OpenPartialHomeomorph UnitAddCircle ℝ where
  toFun b := readPoint (turn a b)
  invFun := lift a
  source := {b | 1 + (turn a b : ℂ).re ≠ 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' t _ := by
    change 1 + (turn a (lift a t) : ℂ).re ≠ 0
    rw [turn_lift]
    exact point_domain _
  left_inv' b h := by
    apply AddCircle.injective_toCircle one_ne_zero
    rw [lift_circle,point_read (turn a b) h,turn,mul_inv_cancel_left]
  right_inv' t _ := by rw [turn_lift,read_point]
  open_source := isOpen_ne_fun (continuous_const.add
    (Complex.continuous_re.comp (turn_cont a))) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := (Complex.continuous_im.comp (turn_cont a)).continuousOn.div
    (continuous_const.add (Complex.continuous_re.comp (turn_cont a))).continuousOn
    (fun _ h => h)
  continuousOn_invFun := (lift_cont a).continuousOn

theorem centered (a : UnitAddCircle) : a ∈ (chart a).source := by
  change 1 + (turn a a : ℂ).re ≠ 0
  norm_num [turn]

theorem encode (a : UnitAddCircle) :
    ContDiff ℝ ∞ (fun t : ℝ => (AddCircle.toCircle ((chart a).symm t) : ℂ)) := by
  change ContDiff ℝ ∞ (fun t : ℝ => (AddCircle.toCircle (lift a t) : ℂ))
  simp only [lift_circle,Circle.coe_mul]
  exact contDiff_const.mul point_smooth

theorem decode {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : UnitAddCircle) (f : E → UnitAddCircle) (x : E) (hx : f x ∈ (chart a).source)
    (hs : ContDiffAt ℝ ∞ (fun z => (AddCircle.toCircle (f z) : ℂ)) x) :
    ContDiffAt ℝ ∞ (fun z => chart a (f z)) x := by
  have ht : ContDiffAt ℝ ∞ (fun z => (turn a (f z) : ℂ)) x := by
    simp only [turn,Circle.coe_mul]
    exact contDiffAt_const.mul hs
  have hr : ContDiffAt ℝ ∞ (fun z => (turn a (f z) : ℂ).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x ht
  have hi : ContDiffAt ℝ ∞ (fun z => (turn a (f z) : ℂ).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x ht
  exact hi.div (contDiffAt_const.add hr) hx

#print axioms chart
#print axioms centered
#print axioms encode
#print axioms decode
end PolarVolumes.Stereo

