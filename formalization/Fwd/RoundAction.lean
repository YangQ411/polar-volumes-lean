import Fwd.Round
import Results.HReebAction
open PolarVolumes PolarVolumes.Analytic LinkIntegral ConeHessian
open MeasureTheory Set Metric Reduction.Patch
open scoped Real ContDiff Manifold Matrix InnerProductSpace
noncomputable section
namespace Fwd.Round
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000
local instance five' : Fact (Module.finrank ℝ E = 5+1) := ⟨rank⟩

def weight {A : Type} [AddCommGroup A] (s : Fin 3 → A) : Fin 3 → A :=
  ![s 1, s 2 - s 0 - s 1, s 0]

theorem weight_inj {A : Type} [AddCommGroup A] : Function.Injective (weight (A := A)) := by
  intro s t h
  have a : s 1 = t 1 := congrFun h 0
  have b : s 2 - s 0 - s 1 = t 2 - t 0 - t 1 := congrFun h 1
  have c : s 0 = t 0 := congrFun h 2
  rw [a,c] at b
  funext i
  fin_cases i
  · exact c
  · exact a
  · exact sub_left_inj.mp (sub_left_inj.mp b)

def rotate (t : Reduction.T) (x : E) : E :=
  WithLp.toLp 2 (fun i => exp (weight t i) * x i)

theorem rotate_norm (t : Reduction.T) (x : E) : ‖rotate t x‖ = ‖x‖ := by
  simp [rotate,PiLp.norm_eq_of_L2]

theorem rotate_add (s t : Reduction.T) (x : E) :
    rotate (s+t) x = rotate s (rotate t x) := by
  ext i
  have r : weight (s+t) i = weight s i + weight t i := by
    fin_cases i <;> simp [weight]; abel
  change exp (weight (s+t) i) * x i = exp (weight s i) * (exp (weight t i) * x i)
  rw [r,exp_add,mul_assoc]

theorem rotate_zero (x : E) : rotate 0 x = x := by
  ext i
  fin_cases i <;> simp [rotate,weight]

def act (t : Reduction.T) (x : S) : S :=
  ⟨rotate t x.val,by rw [mem_sphere_zero_iff_norm,rotate_norm]; exact mem_sphere_zero_iff_norm.mp x.property⟩
theorem effective : Function.Injective act := by
  intro t u h
  apply weight_inj
  funext i
  apply exp_inj
  let x : S := ⟨EuclideanSpace.single i 1,by simp⟩
  have eq := congrArg (fun y : S => y.val i) (congrFun h x)
  simpa [act,rotate,x] using eq

theorem rotate_inner (t : Reduction.T) (x y : E) :
    ⟪rotate t x, rotate t y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have h : rotate t x + rotate t y = rotate t (x+y) := by
    ext i
    simp [rotate,mul_add]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    h,real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y]
  simp [rotate_norm]

theorem rotate_I (t : Reduction.T) (x : E) : rotate t (Complex.I • x) = Complex.I • rotate t x := by
  ext i
  simp [rotate,mul_left_comm]

theorem periods (v : Space) :
    (∀ x : S, act (radians v) x = x) ↔ ∀ i, ∃ k : ℤ, v i = 2*π*k := by
  rw [← radians_period]
  have e (x : S) : act 0 x = x := Subtype.ext (rotate_zero _)
  exact ⟨fun h => effective (funext (fun x => (h x).trans (e x).symm)),fun h => h.symm ▸ e⟩

theorem exp_radians (v : Space) (i : Fin 3) :
    exp (radians v i) = Complex.exp ((v i : ℂ) * Complex.I) := by
  change (AddCircle.toCircle (((1/(2*π)*v i : ℝ)) : UnitAddCircle) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk,Circle.coe_exp]
  congr 3
  field_simp

theorem angle (v : Space) : weight (radians v) = radians (weight v) := by
  funext i
  change weight (fun j => ((1/(2*π) * v j : ℝ) : UnitAddCircle)) i =
    ((1/(2*π) * weight v i : ℝ) : UnitAddCircle)
  fin_cases i <;> simp [weight,mul_sub]

theorem smoothRotate : ContDiff ℝ ∞ (fun p : Space × E => rotate (radians p.1) p.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ ∞ (fun p : Space × E => exp (weight (radians p.1) i) * p.2 i)
  simp only [angle,exp_radians]
  have hw : ContDiff ℝ ∞ (fun p : Space × E => ((weight p.1 i : ℝ) : ℂ)) := by
    exact Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun p : Space × E => weight p.1 i) by
      fin_cases i <;> simp [weight] <;> fun_prop)
  fun_prop

def b : Space := ![1,1,3]
theorem allOne (t : ℝ) (i : Fin 3) : weight (t • b) i = t := by
  fin_cases i <;> simp [weight,b]; ring

theorem onFlow (t : ℝ) (x : S) :
    (act (radians (t • b)) x).val = Complex.exp ((t:ℂ)*Complex.I) • x.val := by
  ext i
  change exp (weight (radians (t • b)) i) * x.val i = _
  rw [angle,exp_radians,allOne]
  rfl

theorem flowDerivative (x : S) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (act (radians (s • b)) x).val)
      (Complex.I • (act (radians (t • b)) x).val) t := by
  simp only [onFlow]
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp.smul_const x.val
  simpa [smul_smul,mul_comm] using h

def action : C(Reduction.T,C(S,S)) :=
  ContinuousMap.curry ⟨fun p => act p.1 p.2,by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    apply Continuous.mul
    · apply exp_cont.comp
      fin_cases i <;> simp [weight] <;> fun_prop
    · exact (PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_snd)⟩

theorem action_smooth :
    ContMDiff ((𝓘(ℝ,Space)).prod (𝓡 5)) (𝓡 5) ∞
      (fun p : Space × ↥S => act (radians p.1) p.2) := by
  have e : ContMDiff ((𝓘(ℝ,Space)).prod (𝓡 5)) 𝓘(ℝ,E) ∞
      (fun p : Space × ↥S => p.2.val) := smooth.2.2.2.2.2.2.comp contMDiff_snd
  exact (smoothRotate.contMDiff.comp (contMDiff_fst.prodMk_space e)).codRestrict_sphere
    (fun x => (act (radians x.1) x.2).property)

theorem group : Function.Injective action ∧
    (∀ t s p, action (t+s) p = action t (action s p)) ∧
    (∀ p, action 0 p = p) ∧
    Function.Surjective radians ∧
    (∀ v, (∀ x, action (radians v) x = x) ↔ ∀ i, ∃ k : ℤ, v i = 2*π*k) :=
  ⟨fun _ _ h => effective (funext (fun x => congrArg (fun f : C(S,S) => f x) h)),
    fun _ _ _ => Subtype.ext (rotate_add _ _ _),fun _ => Subtype.ext (rotate_zero _),
    radians_surjective,periods⟩

#check weight
#print axioms weight
#check weight_inj
#print axioms weight_inj
#check rotate
#print axioms rotate
#check rotate_norm
#print axioms rotate_norm
#check rotate_add
#print axioms rotate_add
#check rotate_zero
#print axioms rotate_zero
#check act
#print axioms act
#check effective
#print axioms effective
#check rotate_inner
#print axioms rotate_inner
#check rotate_I
#print axioms rotate_I
#check periods
#print axioms periods
#check exp_radians
#print axioms exp_radians
#check angle
#print axioms angle
#check smoothRotate
#print axioms smoothRotate
#check b
#print axioms b
#check allOne
#print axioms allOne
#check onFlow
#print axioms onFlow
#check flowDerivative
#print axioms flowDerivative
#check action
#print axioms action
#check action_smooth
#print axioms action_smooth
#check group
#print axioms group
end Fwd.Round
