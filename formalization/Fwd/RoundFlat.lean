import Fwd.RoundCone
open MeasureTheory Set Metric TopologicalSpace
open PolarVolumes PolarVolumes.Analytic LinkIntegral ConeHessian
open scoped Real ContDiff Manifold Matrix InnerProductSpace
noncomputable section
namespace Fwd.Round
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000
local instance fiveFlat : Fact (Module.finrank ℝ E = 5+1) := ⟨rank⟩


def D (a : Space) : E →L[ℝ] E := LinearMap.toContinuousLinearMap {
  toFun := fun x => WithLp.toLp 2 (fun i => (weight a i) • x i)
  map_add' := by intro x y; ext i; simp [smul_add]
  map_smul' := by intro r x; ext i; simp [mul_left_comm]
}

theorem JD (a : Space) (x : E) : J (D a x) = D a (J x) := by
  ext i
  change Complex.I * ((weight a i) • x i) = (weight a i) • (Complex.I * x i)
  rw [mul_smul_comm]

theorem phase (a : Space) (x : E) :
    HasDerivAt (fun s : ℝ => rotate (radians (s • a)) x) (J (D a x)) 0 := by
  let F := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)).symm.toContinuousLinearMap
  have h : HasDerivAt (fun s : ℝ => fun i : Fin 3 =>
        Complex.exp ((s:ℂ)*weight a i*Complex.I) * x i)
      (fun i => Complex.I * ((weight a i) • x i)) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have h := ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      ((weight a i : ℝ) : ℂ)).mul_const Complex.I).cexp.mul_const (x i))
    simpa [Complex.real_smul,mul_assoc,mul_left_comm,mul_comm] using h
  have e : (fun s : ℝ => rotate (radians (s • a)) x) = F ∘ (fun s : ℝ => fun i : Fin 3 =>
      Complex.exp ((s:ℂ)*weight a i*Complex.I) * x i) := by
    funext s
    ext i
    have t : weight (s • a) i = s * weight a i := by
      fin_cases i <;> simp [weight,mul_sub]
    change Reduction.Patch.exp (weight (radians (s • a)) i) * x i = _
    rw [angle,exp_radians,t,Complex.ofReal_mul]
    rfl
  rw [e]
  exact F.hasFDerivAt.comp_hasDerivAt 0 h

theorem symmetric (a : Space) (x y : E) : ⟪x,D a y⟫_ℝ = ⟪D a x,y⟫_ℝ := by
  have k := (phase a x).inner ℝ (phase a (Complex.I • y))
  have e : (fun s : ℝ => ⟪rotate (radians (s • a)) x,rotate (radians (s • a)) (Complex.I • y)⟫_ℝ) =
      fun _ => ⟪x,Complex.I • y⟫_ℝ := funext (fun s => rotate_inner _ _ _)
  have r : rotate (radians ((0:ℝ) • a)) = id := by
    rw [zero_smul,show radians 0 = 0 from (radians_period 0).mpr (fun i => ⟨0,by simp⟩)]
    exact funext rotate_zero
  rw [e] at k
  have c := k.unique (hasDerivAt_const (0:ℝ) ⟪x,Complex.I • y⟫_ℝ)
  rw [r,id_eq,id_eq] at c
  change ⟪x,Complex.I • D a (J y)⟫_ℝ + ⟪Complex.I • D a x, Complex.I • y⟫_ℝ = 0 at c
  rw [← JD,Jiso] at c
  change ⟪x,Complex.I • Complex.I • D a y⟫_ℝ + _ = 0 at c
  rw [J2,inner_neg_right] at c
  linarith

def moment (a : Space) (x : E) : ℝ := (1/2:ℝ) * ⟪D a x,x⟫_ℝ

theorem hamilton (a : Space) (x u : E) :
    ⟪J (J (D a x)),u⟫_ℝ = -fderiv ℝ (moment a) x u := by
  have h := ((D a).differentiableAt (x:=x)).inner ℝ (differentiableAt_id (x:=x))
  change ⟪Complex.I • Complex.I • D a x,u⟫_ℝ =
    -fderiv ℝ (fun p => (1/2:ℝ) * ⟪D a p,id p⟫_ℝ) x u
  rw [J2,inner_neg_left,(h.hasFDerivAt.const_mul (1/2)).fderiv,smul_apply,
    fderiv_inner_apply ℝ (D a).differentiableAt differentiableAt_id,
    ContinuousLinearMap.fderiv,fderiv_id,ContinuousLinearMap.id_apply,id_eq,
    real_inner_comm x (D a u),symmetric,smul_eq_mul]
  ring

theorem diagonal (x : E) : D b x = x := by
  ext i
  change weight b i • x i = x i
  rw [show weight b i = 1 from by simpa using allOne 1 i,one_smul]

theorem cutoff (x : E) : moment b x = ‖x‖^2/2 ∧ (moment b x = 1/2 ↔ x ∈ S) := by
  rw [moment,diagonal,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm]
  refine ⟨by ring,⟨fun h => ?_,fun h => by rw [h];norm_num⟩⟩
  nlinarith [norm_nonneg x]

def flat (X Y : E → E) (x : E) := fderiv ℝ Y x (X x)

theorem parallel (X Y : E → E) (x : E) (hY : DifferentiableAt ℝ Y x) :
    flat X (J ∘ Y) x = J (flat X Y x) := by
  rw [flat,flat,fderiv_comp _ J.differentiableAt hY,J.fderiv]
  rfl

theorem flatness (p : E) (X Y Z : E → E)
    (hX : DifferentiableAt ℝ X p) (hY : DifferentiableAt ℝ Y p) (hZ : ContDiffAt ℝ 2 Z p) :
    flat X (flat Y Z) p - flat Y (flat X Z) p - flat (bracket X Y) Z p = 0 := by
  have d := (hZ.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  unfold flat
  rw [fderiv_clm_apply d hY,fderiv_clm_apply d hX]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    (hZ.isSymmSndFDerivAt (by simp)).eq (X p) (Y p),bracket,map_sub]
  abel

theorem flatmetric (p : E) (X Y Z : E → E)
    (hY : DifferentiableAt ℝ Y p) (hZ : DifferentiableAt ℝ Z p) :
    flat X Y p - flat Y X p = bracket X Y p ∧
    fderiv ℝ (fun t => ⟪Y t,Z t⟫_ℝ) p (X p) = ⟪flat X Y p,Z p⟫_ℝ + ⟪Y p,flat X Z p⟫_ℝ := by
  refine ⟨rfl,?_⟩
  rw [fderiv_inner_apply ℝ hY hZ,add_comm]
  rfl

abbrev Plot := EuclideanSpace ℝ (Fin 5)
theorem plot (u : Plot → ↥S) (x : Plot) (hu : MDifferentiableAt 𝓘(ℝ,Plot) (𝓡 5) u x)
    (v : Plot) : fderiv ℝ (Subtype.val ∘ u) x v =
      embed (u x) (mfderiv 𝓘(ℝ,Plot) (𝓡 5) u x v) := by
  have d := smooth.2.2.2.2.2.2.mdifferentiable (by simp)
  have e := mvfderiv_comp_apply x (d (u x)) hu v
  rw [mvfderiv_eq_fderiv] at e
  exact e

theorem smooth_metric (u : Plot → ↥S) (x : Plot)
    (hu : ContMDiffAt 𝓘(ℝ,Plot) (𝓡 5) ∞ u x) (v w : Plot) :
    ContDiffAt ℝ ∞ (fun z => ⟪fderiv ℝ (Subtype.val ∘ u) z v,fderiv ℝ (Subtype.val ∘ u) z w⟫_ℝ) x ∧
    ⟪fderiv ℝ (Subtype.val ∘ u) x v,fderiv ℝ (Subtype.val ∘ u) x w⟫_ℝ =
    g (u x) (mfderiv 𝓘(ℝ,Plot) (𝓡 5) u x v) (mfderiv 𝓘(ℝ,Plot) (𝓡 5) u x w) := by
  have d : ContDiffAt ℝ ∞ (Subtype.val ∘ u) x :=
    ((smooth.2.2.2.2.2.2 (u x)).comp x hu).contDiffAt
  have e := d.fderiv_right (m:=∞) (by simp)
  refine ⟨(e.clm_apply contDiffAt_const).inner ℝ (e.clm_apply contDiffAt_const),?_⟩
  rw [plot u x (hu.mdifferentiableAt (by simp)) v,plot u x (hu.mdifferentiableAt (by simp)) w,g]

#check D
#print axioms D
#check JD
#print axioms JD
#check phase
#print axioms phase
#check symmetric
#print axioms symmetric
#check moment
#print axioms moment
#check hamilton
#print axioms hamilton
#check diagonal
#print axioms diagonal
#check cutoff
#print axioms cutoff
#check flat
#print axioms flat
#check parallel
#print axioms parallel
#check flatness
#print axioms flatness
#check flatmetric
#print axioms flatmetric
#check Plot
#print axioms Plot
#check plot
#print axioms plot
#check smooth_metric
#print axioms smooth_metric
end Fwd.Round
