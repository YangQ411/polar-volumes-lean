import Results.LiftEnergy

noncomputable section
namespace PolarVolumes.LocalLift
open Area Matrix Filter Topology MeasureTheory Set
open scoped ContDiff

abbrev TwoC := Fin 2 → ℂ
abbrev Ax := Fin 2 × Fin 2

def fluxDiv (V : TwoC → Ax → ℝ) (z : TwoC) :=
  ∑ u, realGrad (fun a => V a u) z u

def planarDiv (G : Plane → Plane) (q : Plane) :=
  (LinearMap.toMatrix' (fderiv ℝ G q).toLinearMap).trace

theorem div_components {G : Plane → Plane} {q : Plane}
    (hg : DifferentiableAt ℝ G q) :
    planarDiv G q = ∑ i, baseGrad (fun a => G a i) q i := by
  unfold planarDiv Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  let P := (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ)
  have h := (P.hasFDerivAt.comp q hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun a => G a i) q = _ at h
  rw [baseGrad,h]
  rfl

def radialFlux (H : Plane → Plane) (z : TwoC) :=
  (L z)ᵀ *ᵥ H (y z)

theorem radial_entry (H : Plane → Plane) (z : TwoC) (u : Ax) :
    radialFlux H z u = (realVec z u / 2) * H (y z) u.1 := by
  simp [radialFlux, Matrix.mulVec,dotProduct,L,ite_mul]

lemma radial_deriv (H : Plane → Plane) (z : TwoC)
    (hd : DifferentiableAt ℝ H (y z)) (u : Ax) :
    realGrad (fun a => radialFlux H a u) z u =
    realVec z u / 2 * (realVec z u / 2 * baseGrad (fun q => H q u.1) (y z) u.1) +
      H (y z) u.1 * (2:ℝ)⁻¹ := by
  let P := (ContinuousLinearMap.proj u.1 : TwoC →L[ℝ] ℂ)
  let R := (if u.2 = 0 then Complex.reCLM else Complex.imCLM).comp P
  have r (a : TwoC) : realVec a u = R a := by
    by_cases h : u.2 = 0 <;> simp [realVec,R,P,h]
  have haxis : R (axis u) = 1 := by rw [← r,axis_single]; simp
  let V : Plane → ℝ := fun q => H q u.1
  have hv : DifferentiableAt ℝ V (y z) := (differentiableAt_pi.mp hd u.1)
  have g := gradient_lift V z hv
  have a := ((R.hasFDerivAt (x:=z)).fun_mul (hasFDerivAt_const ((2:ℝ)⁻¹) z)).fun_mul
    (hv.comp z (y_smooth.differentiable (by simp) z)).hasFDerivAt
  simp_rw [radial_entry,r,div_eq_mul_inv]
  change fderiv ℝ (fun b => R b * (2:ℝ)⁻¹ * (V ∘ y) b) z (axis u) = _
  rw [a.fderiv]
  have hcomp := congrFun g u
  have hc : fderiv ℝ (V ∘ y) z (axis u) =
      (realVec z u / 2 * baseGrad V (y z) u.1) := by
    change realGrad (V ∘ y) z u = _
    rw [g]
    simp [Matrix.mulVec,dotProduct,L,ite_mul]
  simp only [add_apply, smul_apply,
    zero_apply,smul_eq_mul,haxis,hc, ← r]
  dsimp only [V,Function.comp_apply]
  ring

theorem div_radial (H : Plane → Plane) (z : TwoC)
    (hd : DifferentiableAt ℝ H (y z)) :
    fluxDiv (radialFlux H) z = planarDiv (fun a i => a i * H a i) (y z) := by
  have h (i : Fin 2) := differentiableAt_pi.mp hd i
  have d (i : Fin 2) := (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).differentiableAt (x:=y z)
  rw [div_components (G:=fun a i => a i * H a i) (differentiableAt_pi.mpr fun i => (d i).mul (h i)),fluxDiv,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two, radial_deriv H z hd, radial_deriv H z hd]
  have he : baseGrad (fun a : Plane => a i * H a i) (y z) i =
      y z i * baseGrad (fun a => H a i) (y z) i + H (y z) i := by
    let P := (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ)
    change fderiv ℝ (fun a => P a * H a i) (y z) _ = _
    rw [fderiv_fun_mul (d i) (h i),(P.hasFDerivAt (x:=y z)).fderiv]
    simp [P,baseGrad]
  rw [he]
  have yy := y_expand z i
  simp only [realVec,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false]
  conv_rhs => lhs; lhs; rw [yy]
  ring


theorem affine_div (T : Plane ≃ₗ[ℝ] Plane) (q₀ t : Plane) (G : Plane → Plane)
    (d : DifferentiableAt ℝ G (fromCorner T q₀ t)) :
    planarDiv (fun a => T (G (fromCorner T q₀ a))) t = planarDiv G (fromCorner T q₀ t) := by
  let R := T.toContinuousLinearEquiv.toContinuousLinearMap
  have he := ((R.hasFDerivAt).comp t (d.hasFDerivAt.comp t (fromCorner_diff T q₀ t))).fderiv
  change fderiv ℝ (fun a => T (G (fromCorner T q₀ a))) t = _ at he
  unfold planarDiv
  rw [he]
  let M := LinearMap.toMatrix' (fderiv ℝ G (fromCorner T q₀ t)).toLinearMap
  change (LinearMap.toMatrix' (T.toLinearMap.comp
    ((fderiv ℝ G (fromCorner T q₀ t)).toLinearMap.comp T.symm.toLinearMap))).trace = _
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    ← LinearMap.toMatrix'_comp]
  have i : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => T.symm_apply_apply x
  rw [i,LinearMap.toMatrix'_id,Matrix.one_mul]

#print axioms div_radial
#print axioms affine_div
end PolarVolumes.LocalLift
