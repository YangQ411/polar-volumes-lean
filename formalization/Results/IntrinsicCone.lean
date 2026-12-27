import Results.ReebDerivative

noncomputable section
namespace PolarVolumes.Analytic
open Filter Set
open scoped ContDiff Topology

namespace Levi

/-- Infinitesimal positive real action in a chart with diagonal character weights. -/
def euler (w : Fin 3 → ℝ) (a : W) : W := fun i => (w i : ℂ) * a i

def eulerMap (w : Fin 3 → ℝ) : W →L[ℂ] W :=
  ContinuousLinearMap.pi fun i =>
    (w i : ℂ) • (ContinuousLinearMap.proj i : W →L[ℂ] ℂ)

private theorem euler_diff (f : W → ℝ) (A : W →L[ℝ] W) (c : ℝ)
    (he : ∀ a ∈ cylinder, fderiv ℝ f a (A a) = c * f a)
    {a : W} (ha : a ∈ cylinder) (hf : ContDiffAt ℝ 2 f a) (u : W) :
    H f a u (A a) + fderiv ℝ f a (A u) = c * fderiv ℝ f a u := by
  have hd := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  have h := hd.hasFDerivAt.clm_apply (A.hasFDerivAt (x := a))
  have g := (hf.differentiableAt (by norm_num)).hasFDerivAt.const_smul c
  have hg : (fun x => fderiv ℝ f x (A x)) =ᶠ[𝓝 a] (fun x => c • f x) := by
    filter_upwards [Patch.open_cylinder.eventually_mem ha] with x hx
    exact he x hx
  have hh := DFunLike.congr_fun (h.unique (g.congr_of_eventuallyEq hg)) u
  simpa [H,add_comm] using hh

/-- Euler homogeneity and invariance under the imaginary Euler direction
identify the metric dual of the radial generator on the entire cylinder. -/
theorem radial_metric (w : Fin 3 → ℝ) (f : W → ℝ)
    (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ f a)
    (hr : ∀ a ∈ cylinder, fderiv ℝ f a (euler w a) = 2*f a)
    (hi : ∀ a ∈ cylinder, fderiv ℝ f a (Complex.I • euler w a) = 0)
    (a : W) (ha : a ∈ cylinder) :
    (∀ v, normalizedMetric f a (euler w a) v = fderiv ℝ f a v) ∧
    normalizedMetric f a (euler w a) (euler w a) = 2*f a := by
  have hf : ContDiffAt ℝ 2 f a := (hs _ ha).of_le (by simp)
  let A := (eulerMap w).restrictScalars ℝ
  have hJ (v : W) : (J.comp A) (Complex.I • v) = -A v := by
    change Complex.I • eulerMap w (Complex.I • v) = -(eulerMap w v)
    rw [map_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
  have eq (v : W) : normalizedMetric f a (euler w a) v = fderiv ℝ f a v := by
    have hd := euler_diff f A 2 hr ha hf v
    have hj := euler_diff f (J.comp A) 0 (by
      intro x hx
      rw [zero_mul]
      exact hi _ hx) ha hf (Complex.I • v)
    rw [hJ,map_neg,zero_mul] at hj
    rw [metric_symm hf,metric_apply,L]
    change 2 * ((H f a v (A a) + H f a (Complex.I • v) (J.comp A a)) / 4) = _
    linarith
  exact ⟨eq,(eq _).trans (hr _ ha)⟩

private lemma H_scale (c : ℝ) {f : W → ℝ} {a : W} (hf : ContDiffAt ℝ 2 f a) (u v : W) :
    H (fun y => c * f y) a u v = c * H f a u v := by
  have he : fderiv ℝ (fun y => c * f y) =ᶠ[𝓝 a] c • fderiv ℝ f := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact ((hx.differentiableAt (by norm_num)).hasFDerivAt.const_smul c).fderiv
  have d := (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  unfold H
  rw [he.fderiv_eq,(d.hasFDerivAt.const_smul c).fderiv]
  rfl

theorem metric_homothety (f : W → ℝ) (A : W →L[ℂ] W) (c : ℝ)
    (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ f a)
    (h : ∀ a ∈ cylinder, f (A a) = c * f a) {a : W}
    (ha : a ∈ cylinder) (hb : A a ∈ cylinder) (u v : W) :
    normalizedMetric f (A a) (A u) (A v) = c * normalizedMetric f a u v := by
  have he : f ∘ A =ᶠ[𝓝 a] fun y => c * f y := by
    filter_upwards [Patch.open_cylinder.eventually_mem ha] with x hx
    exact h _ hx
  have h₁ : ContDiffAt ℝ 2 f a := (hs _ ha).of_le (by simp)
  have h₂ : ContDiffAt ℝ 2 f (A a) := (hs _ hb).of_le (by simp)
  have eq := L_comp (A.analyticAt a) h₂ u v
  rw [A.hasFDerivAt.fderiv] at eq
  have hc (p q : W) : H (f ∘ A) a p q = H (fun y => c * f y) a p q := by
    rw [H,H,(he.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [metric_apply,metric_apply,← eq]
  simp only [L,hc,H_scale c h₁]
  ring



/-- The angular summand is the tangent space to the level surface of 2f. -/
theorem splitting_at_unit (w : Fin 3 → ℝ) (f : W → ℝ)
    (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ f a)
    (hr : ∀ a ∈ cylinder, fderiv ℝ f a (euler w a) = 2*f a)
    (hi : ∀ a ∈ cylinder, fderiv ℝ f a (Complex.I • euler w a) = 0)
    {a : W} (ha : a ∈ cylinder) (hu : 2 * f a = 1)
    {u v : W} (h₁ : fderiv ℝ f a u = 0) (h₂ : fderiv ℝ f a v = 0) (s t : ℝ) :
    normalizedMetric f a (u + s • euler w a) (v + t • euler w a) =
      normalizedMetric f a u v + s*t := by
  have h := radial_metric w f hs hr hi a ha
  have hf : ContDiffAt ℝ 2 f a := (hs _ ha).of_le (by simp)
  have hx := (metric_symm hf u (euler w a)).trans ((h.1 u).trans h₁)
  simp [map_add,map_smul,hx,(h.1 v).trans h₂,h.2.trans hu,mul_comm t s]

theorem transverse (w : Fin 3 → ℝ) (f : W → ℝ)
    (hr : ∀ a ∈ cylinder, fderiv ℝ f a (euler w a) = 2*f a)
    {a : W} (ha : a ∈ cylinder) (hu : 2 * f a = 1) :
    Function.Surjective (fderiv ℝ f a) ∧
      ∀ v : W, ∃! p : ℝ × W, fderiv ℝ f a p.2 = 0 ∧ v = p.2 + p.1 • euler w a := by
  have h := (hr _ ha).trans hu
  constructor
  · exact fun c => ⟨c • euler w a,by simp [h]⟩
  intro v
  refine ⟨(fderiv ℝ f a v,v - fderiv ℝ f a v • euler w a),⟨by simp [h],by simp⟩,?_⟩
  rintro ⟨s,u⟩ ⟨hd,he⟩
  simp only at hd he
  rw [he]
  simp [h,hd]



def dilation (w : Fin 3 → ℝ) (r : ℝ) : W →L[ℂ] W :=
  ContinuousLinearMap.pi fun i =>
    Complex.exp ((Real.log r : ℂ) * (w i : ℂ)) • (ContinuousLinearMap.proj i : W →L[ℂ] ℂ)

def coneAction (w : Fin 3 → ℝ) (p : ℝ × W) : W :=
  fun i => Complex.exp ((Real.log p.1 : ℂ) * (w i : ℂ)) * p.2 i

theorem coneAction_eq (w : Fin 3 → ℝ) (r : ℝ) (a : W) :
    coneAction w (r,a) = dilation w r a := rfl

theorem smooth_action (w : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) (a : W) :
    ContDiffAt ℝ ∞ (coneAction w) (r,a) := by
  apply contDiffAt_pi.mpr
  intro i
  unfold coneAction
  have h : ContDiffAt ℝ ∞ (fun p : ℝ × W => Real.log p.1) (r,a) :=
    (show ContDiffAt ℝ ∞ Prod.fst (r,a) by fun_prop).log hr.ne'
  have ho : ContDiffAt ℝ ∞ (fun p : ℝ × W => (Real.log p.1 : ℂ)) (r,a) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (r,a) h
  exact (ho.mul contDiffAt_const).cexp.mul (by fun_prop)

theorem action_derivative (w : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) (a : W) (s : ℝ) (u : W) :
    fderiv ℝ (coneAction w) (r,a) (s,u) =
      dilation w r (u + (s/r) • euler w a) := by
  have hl : HasDerivAt (fun t : ℝ => (r,a) + t • (s,u)) (s,u) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (s,u)).const_add (r,a))
  have hd := ((smooth_action w hr a).differentiableAt (by simp)).hasFDerivAt
  have hm := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hp : HasDerivAt (fun t : ℝ => r + t * s) s 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const s).const_add r)
  have hlog : HasDerivAt (fun t : ℝ => Real.log (r + t*s)) (s/r) 0 := by
    simpa using hp.log (by simpa using hr.ne')
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hlog
  suffices he : HasDerivAt (coneAction w ∘ fun t : ℝ => (r,a) + t • (s,u))
      (dilation w r (u + (s/r) • euler w a)) 0 from hm.unique he
  apply hasDerivAt_pi.mpr
  intro i
  have hq : HasDerivAt (fun t : ℝ => a i + t • u i) (u i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (u i)).const_add (a i))
  have he := (hc.mul_const (w i : ℂ)).cexp.mul hq
  convert he using 1
  · rfl
  · simp [dilation,euler,Complex.real_smul]
    ring

theorem preserves_cylinder (w : Fin 3 → ℝ) (r : ℝ) {a : W} (ha : a ∈ cylinder) :
    dilation w r a ∈ cylinder := mul_ne_zero (Complex.exp_ne_zero _) ha

/-- The pullback of the normalized metric to positive radii and the unit level
of 2f is dr² plus r² times the metric on the level, including on chart axes. -/
theorem cone_splitting (w : Fin 3 → ℝ) (f : W → ℝ)
    (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ f a)
    (hd : ∀ a ∈ cylinder, fderiv ℝ f a (euler w a) = 2*f a)
    (hi : ∀ a ∈ cylinder, fderiv ℝ f a (Complex.I • euler w a) = 0)
    (hscale : ∀ r : ℝ, 0 < r → ∀ a ∈ cylinder, f (dilation w r a) = r^2 * f a)
    {a : W} (ha : a ∈ cylinder) (hu : 2 * f a = 1) {r : ℝ} (hr : 0 < r)
    {u v : W} (h₁ : fderiv ℝ f a u = 0) (h₂ : fderiv ℝ f a v = 0) (s t : ℝ) :
    normalizedMetric f (coneAction w (r,a)) (fderiv ℝ (coneAction w) (r,a) (s,u))
      (fderiv ℝ (coneAction w) (r,a) (t,v)) =
        s*t + r^2 * normalizedMetric f a u v := by
  rw [coneAction_eq,action_derivative w hr,action_derivative w hr,
    metric_homothety f _ _ hs (hscale r hr) ha (preserves_cylinder w r ha),
    splitting_at_unit w f hs hd hi ha hu h₁ h₂]
  field_simp
  ring

end Levi

namespace Patch
open Levi Area Transfer Moment Comparison
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] {v : ι → Vec} (P : Patch v)

def velocities (z : Plane) : Fin 3 → ℝ := fun i => frequency (direction z) (P.weights i)

omit [Fintype ι] in
theorem dilation_diagonal (z : Plane) (r : ℝ) (a : W) :
    dilation (P.velocities z) r a = P.diagonal (uniformize (radialLog z (Real.log r))) a := by
  funext i
  simp [diagonal,radial_multiplier,dilation,velocities]

theorem write_coneAction (z : Plane) (r : ℝ) {a : W} (ha : a ∈ cylinder) :
    P.write (coneAction (P.velocities z) (r,a)) = radial z (Real.log r) (P.write a) := by
  rw [coneAction_eq,P.dilation_diagonal,P.write_diagonal (uniformize_torus _) ha]
  rfl

theorem chart_scale (z : Plane) (Φ : target v → ℝ)
    (scale : ∀ s x, Φ (radial z s x) = Real.exp (2*s)*Φ x)
    (r : ℝ) (hr : 0 < r) (a : W) (ha : a ∈ cylinder) :
    (Φ ∘ P.write) (dilation (P.velocities z) r a) = r^2 * (Φ ∘ P.write) a := by
  rw [← coneAction_eq,Function.comp_apply,P.write_coneAction _ _ ha,scale,
    two_mul,Real.exp_add,Real.exp_log hr,pow_two]
  rfl

theorem chart_radial_metric (z : Plane) (Φ : target v → ℝ)
    (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) a)
    (scale : ∀ s x, Φ (radial z s x) = Real.exp (2*s)*Φ x)
    (inv : ∀ t : Reduction.T, ∀ x, Φ (twist t x) = Φ x)
    (a : W) (ha : a ∈ cylinder) :
    (∀ u, normalizedMetric (Φ ∘ P.write) a (P.eulerField z a) u =
      fderiv ℝ (Φ ∘ P.write) a u) ∧
    normalizedMetric (Φ ∘ P.write) a (P.eulerField z a) (P.eulerField z a) = 2 * Φ (P.write a) :=
  radial_metric (P.velocities z) _ hs (P.radial_df z Φ hs scale) (P.angular_df z Φ hs inv) a ha

theorem chart_cone_splitting (z : Plane) (Φ : target v → ℝ)
    (hs : ∀ a ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) a)
    (scale : ∀ s x, Φ (radial z s x) = Real.exp (2*s)*Φ x)
    (inv : ∀ t : Reduction.T, ∀ x, Φ (twist t x) = Φ x)
    {a : W} (ha : a ∈ cylinder) (hu : 2 * Φ (P.write a) = 1) {r : ℝ} (hr : 0 < r)
    {u v : W} (h₁ : fderiv ℝ (Φ ∘ P.write) a u = 0) (h₂ : fderiv ℝ (Φ ∘ P.write) a v = 0)
    (s t : ℝ) :
    let H := Φ ∘ P.write
    let C := coneAction (P.velocities z)
    normalizedMetric H (C (r,a)) (fderiv ℝ C (r,a) (s,u)) (fderiv ℝ C (r,a) (t,v)) =
      s*t + r^2 * normalizedMetric H a u v :=
  cone_splitting (P.velocities z) _ hs (P.radial_df z Φ hs scale) (P.angular_df z Φ hs inv)
    (P.chart_scale z Φ scale) ha hu hr h₁ h₂ s t

end Patch
end PolarVolumes.Analytic
end