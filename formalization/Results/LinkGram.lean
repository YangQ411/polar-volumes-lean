import Results.CompactCone
import Results.FlowTransfer

noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral
open Area Transverse ConeHessian Set Filter Patch Levi Moment
open PentagonToric (Vec)
open scoped ContDiff Topology Real Matrix

variable {K : Set Plane} (S : Solution K) (z : Plane)
def third (s : Plane) := -(3*Real.log 2) - S.ψ s
def liftX (s : Plane) : Space :=
  ![s 0 / 3 + z 0 * third S s, s 1 / 3 + z 1 * third S s, third S s]
def graph (s : Plane) (θ : Space) : W := fun i => (liftX S z s i : ℂ) + (2:ℂ) * θ i * Complex.I
def tangentX (s h : Plane) : Space :=
  ![h 0 / 3 - z 0 * dot (S.q s) h, h 1 / 3 - z 1 * dot (S.q s) h, -dot (S.q s) h]
def tangent (s h : Plane) (a : Space) : W :=
  fun i => (tangentX S z s h i : ℂ) + (2:ℂ) * a i * Complex.I

theorem transX (s : Plane) : transverse z (liftX S z s) = (3:ℝ)⁻¹ • s := by
  ext i
  fin_cases i <;> simp [transverse,liftX] <;> ring

theorem transT (s h : Plane) : transverse z (tangentX S z s h) = (3:ℝ)⁻¹ • h := by
  ext i
  fin_cases i <;> simp [transverse,tangentX] <;> ring

theorem real_graph (s : Plane) (θ : Space) : logReal (graph S z s θ) = liftX S z s := by
  ext i
  simp [logReal,graph]

theorem real_tangent (s h : Plane) (a : Space) :
    logReal (tangent S z s h a) = tangentX S z s h := by
  ext i
  simp [logReal,tangent]

theorem imag_tangent (s h : Plane) (a : Space) :
    logReal (Complex.I • tangent S z s h a) = (-2:ℝ) • a := by
  ext i
  simp [logReal,tangent,Complex.mul_re,Complex.mul_im]

theorem unit_value (s : Plane) : cone z S.potential (liftX S z s) = 1/2 := by
  rw [cone,transX,Solution.potential,smul_inv_smul₀ (by norm_num : (3:ℝ) ≠ 0)]
  change Real.exp (third S s / 3 + S.ψ s / 3) = _
  rw [third,show -(3*Real.log 2) - S.ψ s = -Real.log 2*3-S.ψ s by ring,
    show (-Real.log 2*3-S.ψ s)/3+S.ψ s/3 = -Real.log 2 by ring,Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ)<2),one_div]

theorem d_graph (s h : Plane) (θ a : Space) :
    HasDerivAt (fun t : ℝ => graph S z (s+t • h) (θ+t • a)) (tangent S z s h a) 0 := by
  have dt : HasDerivAt (fun t : ℝ => third S (s+t • h)) (-dot (S.q s) h) 0 := by
    simpa [third] using (S.second.grad s h).const_sub (-(3*Real.log 2))
  have dn (i : Fin 2) : HasDerivAt (fun t : ℝ => (s+t • h) i / 3 +
      z i * third S (s+t • h)) (h i/3 - z i*dot (S.q s) h) 0 := by
    simpa [sub_eq_add_neg] using ((((hasDerivAt_id' (0:ℝ)).mul_const (h i)).const_add (s i)).div_const 3).fun_add
      (dt.const_mul (z i))
  have d (i : Fin 3) : HasDerivAt (fun t : ℝ => liftX S z (s+t • h) i) (tangentX S z s h i) 0 := by
    fin_cases i
    · exact dn 0
    · exact dn 1
    · exact dt
  apply hasDerivAt_pi.mpr
  intro i
  have da : HasDerivAt (fun t : ℝ => (θ+t • a) i) (a i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (a i)).const_add (θ i)
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (d i)).add
    (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 da).const_mul 2).mul_const Complex.I)

variable {ι : Type} [Fintype ι] {v : ι → Vec} (P : Patch v)
def vector (s : Plane) (θ : Space) (h : Plane) (a : Space) :=
  fderiv ℂ P.expo (graph S z s θ) (tangent S z s h a)

omit [Fintype ι] in
theorem d_section (s h : Plane) (θ a : Space) :
    HasDerivAt (fun t : ℝ => P.expo (graph S z (s+t • h) (θ+t • a))) (vector S z P s θ h a) 0 := by
  have d := (P.expo_analytic (graph S z s θ)).differentiableAt.hasFDerivAt.restrictScalars ℝ
  exact d.comp_hasDerivAt_of_eq 0 (d_graph S z s h θ a) (by simp)

variable {Φ : target v → ℝ}
  (he : ∀ w : W, ∀ y : target v, (∀ a, y.val a = χ (uniformize w) a.val) →
      Φ y = cone z S.potential (logReal w))
  (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) a)
include he
omit hs in
theorem on_level (s : Plane) (θ : Space) : 2 * Φ (P.write (P.expo (graph S z s θ))) = 1 := by
  rw [he _ _ (P.expo_character _),real_graph,unit_value]
  norm_num

include hs
set_option maxHeartbeats 450000 in
theorem pairing (s : Plane) (θ : Space) (h j : Plane) (a b : Space) :
    normalizedMetric (Φ ∘ P.write) (P.expo (graph S z s θ))
      (vector S z P s θ h a) (vector S z P s θ j b) =
      dot (step (S.H s) h) j / 12 + entry z (S.q s) ((3:ℝ) • S.H s) b a := by
  let w := graph S z s θ
  have e : (Φ ∘ P.write) ∘ P.expo = cone z S.potential ∘ logReal := by
    funext x
    exact he _ _ (P.expo_character x)
  have ht : ContDiffAt ℝ 2 (Φ ∘ P.write) (P.expo w) :=
    (hs _ (P.expo_torus _ 2)).of_le (by simp)
  have hf : ContDiffAt ℝ 2 (cone z S.potential ∘ logReal) w := by
    rw [← e]
    exact ht.comp w ((P.expo_analytic w).contDiffAt.restrict_scalars ℝ)
  rw [metric_apply,vector,vector,← L_comp (P.expo_analytic w) ht,e,L,real_mixed hf,real_mixed hf]
  have mix (u v : Space) : direct (direct (cone z S.potential) u) v (logReal w) =
      1/2 * entry z (S.q s) ((3:ℝ) • S.H s) u v := by
    have dm := (cone_mixed S.second_scaled z u v (logReal w)).deriv
    simp only [w,real_graph,unit_value,transX,Solution.grad,Solution.hess,
      smul_inv_smul₀ (by norm_num : (3:ℝ) ≠ 0)] at dm
    rw [show logReal w = _ from real_graph S z s θ]
    exact dm
  simp only [mix,real_tangent,imag_tangent]
  simp only [entry,ConeHessian.slope,transT]
  simp [transverse,tangentX,step,dot]
  ring


abbrev Index := (Fin 2) ⊕ (Fin 3)
def base : Index → Plane
  | Sum.inl i => Pi.single i 1
  | Sum.inr _ => 0
def angle : Index → Space
  | Sum.inl _ => 0
  | Sum.inr i => axis i

def gram (Φ : target v → ℝ) (s : Plane) (θ : Space) : Matrix Index Index ℝ :=
  Matrix.of fun i j => normalizedMetric (Φ ∘ P.write) (P.expo (graph S z s θ))
    (vector S z P s θ (base i) (angle i)) (vector S z P s θ (base j) (angle j))

theorem blocks (s : Plane) (θ : Space) :
    gram S z P Φ s θ = Matrix.fromBlocks ((1/12:ℝ) • (S.H s)ᵀ) 0 0
      ((core z (S.q s) ((3:ℝ) • S.H s))ᵀ) := by
  ext i j
  rw [gram,Matrix.of_apply,pairing S z P he hs]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      fin_cases i <;> fin_cases j <;>
        simp [base,angle,entry,ConeHessian.slope,step,dot,transverse] <;> ring
    | inr j =>
      simp [base,angle,entry,ConeHessian.slope,step,dot,transverse]
  | inr i =>
    cases j with
    | inl j => simp [base,angle,entry,ConeHessian.slope,step,dot,transverse]
    | inr j => simp [base,angle,core,step,dot]

theorem density (s : Plane) (θ : Space) :
    Real.sqrt (gram S z P Φ s θ).det = Real.exp (-S.ψ s)/12 := by
  rw [blocks S z P he hs,Matrix.det_fromBlocks_zero₂₁,Matrix.det_smul,Matrix.det_transpose,
    Matrix.det_transpose,det_core,Matrix.det_smul,S.equation]
  simp only [Fintype.card_fin]
  convert Real.sqrt_sq (show 0 ≤ Real.exp (-S.ψ s)/12 by positivity) using 2
  ring

#print axioms density
end PolarVolumes.Analytic.LinkIntegral
