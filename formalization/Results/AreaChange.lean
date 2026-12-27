import Results.LinkData
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment MeasureTheory
open PentagonToric (Vec)
open scoped ContDiff Topology Real Matrix
abbrev Domain := Plane × Space
def frame : Module.Basis Index ℝ Domain := (Pi.basisFun ℝ (Fin 2)).prod (Pi.basisFun ℝ (Fin 3))

def tensor (g : W →L[ℝ] W →L[ℝ] ℝ) (L : Domain →L[ℝ] W) :=
  Matrix.of fun i j => g (L (frame i)) (L (frame j))

theorem pullback (g : W →L[ℝ] W →L[ℝ] ℝ) (L : Domain →L[ℝ] W) (A : Domain →L[ℝ] Domain) :
    tensor g (L.comp A) = (LinearMap.toMatrix frame frame A.toLinearMap)ᵀ *
      tensor g L * LinearMap.toMatrix frame frame A.toLinearMap := by
  ext i j
  simp only [tensor,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    LinearMap.toMatrix_apply,ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply]
  conv_lhs =>
    rw [← frame.sum_repr (A (frame i)),← frame.sum_repr (A (frame j))]
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    smul_eq_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j' _
  apply Finset.sum_congr rfl
  intro i' _
  ring

def weight (G : W → W →L[ℝ] W →L[ℝ] ℝ) (p : Domain → W) (x : Domain) :=
  Real.sqrt (tensor (G (p x)) (fderiv ℝ p x)).det

theorem reparametrize (G : W → W →L[ℝ] W →L[ℝ] ℝ) (p : Domain → W)
    (A : Domain → Domain) {B : Set Domain} (hB : MeasurableSet B) (inj : InjOn A B)
    (hA : ∀ x ∈ B, DifferentiableAt ℝ A x) (hp : ∀ x ∈ B, DifferentiableAt ℝ p (A x)) :
    (∫ y in A '' B, weight G p y) = ∫ x in B, weight G (p ∘ A) x := by
  rw [Measure.volume_eq_prod,integral_image_eq_integral_abs_det_fderiv_smul (f := A) (f' := fderiv ℝ A) (volume.prod volume) hB
    (fun x hx => (hA x hx).hasFDerivAt.hasFDerivWithinAt) inj]
  refine setIntegral_congr_fun hB fun x hx => ?_
  simp only [weight,Function.comp_apply,fderiv_comp x (hp x hx) (hA x hx),pullback,
    Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix,smul_eq_mul]
  rw [show ∀ a b : ℝ, a*b*a = a^2*b by intros; ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs]

theorem frame_eq (i : Index) : frame i = (base i,angle i) := by
  cases i <;> simp [frame,Module.Basis.prod_apply,base,angle]
  ext j
  simp [Pi.single_apply,axis,eq_comm]

variable {K : Set Plane} (S : Solution K) (z : Plane)
variable {ι : Type} [Fintype ι] {v : ι → Vec} (P : Patch v)
def param (x : Domain) := P.expo (graph S z x.1 x.2)

omit [Fintype ι] in
theorem param_diff : Differentiable ℝ (param S z P) := by
  have h : Differentiable ℝ (fun x : Domain => graph S z x.1 x.2) := by
    have := S.differentiable
    apply differentiable_pi.mpr
    intro i
    fin_cases i <;> simp [graph,liftX,third] <;> fun_prop
  exact (show Differentiable ℝ P.expo from fun w =>
    (P.expo_analytic w).differentiableAt.restrictScalars ℝ).comp h

omit [Fintype ι] in
theorem param_deriv (x u : Domain) :
    fderiv ℝ (param S z P) x u = vector S z P x.1 x.2 u.1 u.2 := by
  have h : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  exact ((param_diff S z P x).hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)).unique
    (d_section S z P x.1 u.1 x.2 u.2)

theorem coord_gram (Φ : target v → ℝ) (x : Domain) :
    tensor (normalizedMetric (Φ ∘ P.write) (param S z P x)) (fderiv ℝ (param S z P) x) =
    gram S z P Φ x.1 x.2 := by
  ext i j
  simp only [tensor,Matrix.of_apply,frame_eq,param_deriv,gram]
  rfl


variable {Φ : target v → ℝ}
  (he : ∀ w : W, ∀ y : target v, (∀ a, y.val a = χ (uniformize w) a.val) →
      Φ y = cone z S.potential (logReal w))
  (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) a)
include he hs

theorem weight_formula (x : Domain) :
    weight (normalizedMetric (Φ ∘ P.write)) (param S z P) x = Real.exp (-S.ψ x.1)/12 := by
  rw [weight,coord_gram,density S z P he hs]

theorem area_eq :
    (∫ x in univ ×ˢ angles, weight (normalizedMetric (Φ ∘ P.write)) (param S z P) x)
      = (∫ s, ∫ a in angles, Real.sqrt (gram S z P Φ s a).det) := by
  simp only [weight_formula S z P he hs,density S z P he hs]
  rw [Measure.volume_eq_prod]
  have h := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun s => Real.exp (-S.ψ s)/12) (fun _ : Space => (1:ℝ)) univ angles
  simp only [mul_one,setIntegral_univ,setIntegral_const,smul_eq_mul,integral_const_mul] at h ⊢
  rw [h,mul_comm]

theorem mass_in_coordinates (A : Domain → Domain) {B : Set Domain}
    (hB : MeasurableSet B) (hb : BijOn A B (univ ×ˢ angles))
    (hA : ∀ x ∈ B, DifferentiableAt ℝ A x) :
    (∫ x in B, weight (normalizedMetric (Φ ∘ P.write)) (param S z P ∘ A) x) =
    (∫ s, ∫ a in angles, Real.sqrt (gram S z P Φ s a).det) := by
  rw [← reparametrize _ _ A hB hb.injOn hA (fun x _ => param_diff S z P _),
    hb.image_eq,area_eq S z P he hs]

omit he hs [Fintype ι] in
theorem tensor_injective (g : W →L[ℝ] W →L[ℝ] ℝ) (L : Domain →L[ℝ] W)
    (hn : (tensor g L).det ≠ 0) : Function.Injective L := by
  have mul (x : Domain) (i : Index) :
      ((tensor g L) *ᵥ (fun j => frame.repr x j)) i = g (L (frame i)) (L x) := by
    conv_rhs => rw [← frame.sum_repr x]
    simp only [Matrix.mulVec,dotProduct,tensor,Matrix.of_apply,map_sum,map_smul,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  intro x y h
  apply frame.repr.injective
  have e : (fun j => frame.repr x j) = (fun j => frame.repr y j) := by
    apply Matrix.mulVec_injective_of_det_ne_zero hn
    funext i
    rw [mul,mul,h]
  exact Finsupp.ext fun i => congrFun e i

theorem param_immersion (x : Domain) :
    Function.Injective (fderiv ℝ (param S z P) x) := by
  apply tensor_injective (normalizedMetric (Φ ∘ P.write) (param S z P x))
  rw [coord_gram]
  intro h
  have e := density S z P he hs x.1 x.2
  rw [h,Real.sqrt_zero] at e
  exact (show 0 < Real.exp (-S.ψ x.1)/12 by positivity).ne e

#print axioms param_immersion
#print axioms mass_in_coordinates
#print axioms reparametrize
#print axioms coord_gram
end PolarVolumes.Analytic.LinkIntegral
