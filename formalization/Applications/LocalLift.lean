import Results.EPolygonMain

noncomputable section
namespace PolarVolumes.LocalLift.EConsumer
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet Continuation
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 420000
set_option linter.unusedSectionVars false

section Tangent
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A continuous competing zero germ is the same germ. The two-sided
equivalence also recovers the derivative in the unknown direction. -/
theorem germ {D : ℝ × X × ℝ → Y × ℝ} {n : X →L[ℝ] ℝ} {g : Y}
    {B : (X × ℝ) ≃L[ℝ] (Y × ℝ)} {u : ℝ → X × ℝ}
    (hu : flowData D n g B u) :
    u 0 = 0 ∧ D (0,u 0) = 0 ∧
    (∀ᶠ e in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ u e ∧ D (e,u e) = 0) ∧
    (∀ w : ℝ → X × ℝ, w 0 = 0 → ContinuousAt w 0 →
      (∀ᶠ e in 𝓝 (0:ℝ), D (e,w e) = 0) → w =ᶠ[𝓝 0] u) ∧
    B (deriv u 0) = (-g,0) ∧ n (deriv u 0).1 = 0 ∧
    ∀ w : X × ℝ, fderiv ℝ D 0 (0,w) = B w := by
  obtain ⟨hz,_,he,hu0,_,hd,hs,hl⟩ := hu
  have hb : B (deriv u 0) = (-g,0) := by rw [hd.deriv,B.apply_symm_apply]
  have hmean : (fun e => n (u e).1) =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) :=
    hs.mono fun e h => h.2.2
  refine ⟨hu0,?_,hs.mono fun e h => ⟨h.1,h.2.1⟩,?_,hb,?_,?_⟩
  · rw [hu0]; exact hz
  · intro w h0 hc hw
    have ht : Tendsto (fun t => (t,w t)) (𝓝 0) (𝓝 (0:ℝ × X × ℝ)) := by
      have h := (continuousAt_id (x:=(0:ℝ))).prodMk_nhds hc
      rw [h0] at h
      exact h
    filter_upwards [ht.eventually hl,hw] with e ha he
    exact ((ha.mp he)).symm
  · have h := (n.comp (ContinuousLinearMap.fst ℝ X ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
    rw [hd.deriv]
    exact h.unique ((hasDerivAt_const (x:=(0:ℝ)) (c:=(0:ℝ))).congr_of_eventuallyEq hmean)
  · intro w
    exact DFunLike.congr_fun he w

#print axioms germ
end Tangent

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {A : Cover I Z4 Plane} {α : ℝ}
    {f₀ : Plane → ℝ} {p₀ : Plane → Plane}
    {height : ∀ i, (v i).2.2 = 1}
    {hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2}
    {T : PathData (body v z) f₀ p₀}
    {f : Plane → ℝ} {p k : Plane → Plane} {j : Route} {t c : ℝ}

/-- The tangent solves the actual shifted linear equation with reference mean zero.
Both inverse identities are exercised at arbitrary unknowns and arbitrary loads. -/
theorem tangent (h : OpenAt height hv T A α k f p j t c) :
    ∃ (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
      (Q : QuadraticMap (A.TwoSpace α) (A.ZeroSpace α))
      (n : A.TwoSpace α →L[ℝ] ℝ) (a : A.TwoSpace α) (g : A.ZeroSpace α)
      (B : (A.TwoSpace α × ℝ) ≃L[ℝ] (A.ZeroSpace α × ℝ)) (C : ℝ)
      (u : ℝ → A.TwoSpace α × ℝ),
      let D := nonlinear j t L Q n a g
      let v' := deriv u 0
      GeometricOperator v F z k α L ∧
      (∀ x, descend g (p x) = parameter j f f₀ p₀ x) ∧
      (∀ y : A.TwoSpace α × ℝ, B.symm (B y) = y) ∧
      (∀ w : A.ZeroSpace α × ℝ, B (B.symm w) = w) ∧
      0 < C ∧
      (∀ w d, ‖(B.symm (w,d)).1‖ + |(B.symm (w,d)).2| ≤ C * (‖w‖ + |d|)) ∧
      u 0 = 0 ∧ D (0,u 0) = 0 ∧
      (∀ᶠ e in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ u e ∧ D (e,u e) = 0) ∧
      (∀ w : ℝ → A.TwoSpace α × ℝ, w 0 = 0 → ContinuousAt w 0 →
        (∀ᶠ e in 𝓝 (0:ℝ), D (e,w e) = 0) → w =ᶠ[𝓝 0] u) ∧
      HasDerivAt u (B.symm (-g,0)) 0 ∧
      fderiv ℝ D 0 (0,v') = (-g,0) ∧
      L v'.1 + (Continuation.slope j*t) • A.inclusion α v'.1 - v'.2 • A.inclusion α a = -g ∧
      (∫ x, jetValue v'.1 (p x) ∂jacMeasure p₀) = 0 ∧
      ‖v'.1‖ + |v'.2| ≤ C * ‖g‖ ∧
      (Continuation.slope j * t = 0 →
        v'.2 = -(∫ q in body v z, descend (-g) q) / volume.real (body v z)) := by
  obtain ⟨L,Q,n,a,g,B,C,hI,_,hg,_,u,hu,_⟩ := h
  obtain ⟨hC,hL,_,hm,_,hB,hbound⟩ := hI
  obtain ⟨h0,hz,hs,hl,hv',hn,hd⟩ := germ hu
  have ht := hu.2.2.2.2.2.1
  refine ⟨L,Q,n,a,g,B,C,u,?_⟩
  intro D v'
  refine ⟨hL,hg,B.symm_apply_apply,B.apply_symm_apply,hC,fun w d => (hbound w d).1,
    h0,hz,hs,hl,ht,(hd v').trans hv',?_,(hm v'.1).symm.trans hn,?_,?_⟩
  · exact congrArg Prod.fst ((hB v'.1 v'.2).symm.trans hv')
  · unfold v'
    rw [ht.deriv]
    have he := (hbound (-g) 0).1
    have hn' : ‖-g‖ = ‖g‖ := norm_neg g
    rw [hn',abs_zero,add_zero] at he
    exact he
  · unfold v'
    rw [ht.deriv]
    exact (hbound (-g) 0).2

#print axioms tangent

/-- A global smooth extension of the correction, its boundary gradient,
and a strictly positive cleared determinant for the same Legendre pair. -/
def Labelled (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : Target (body v z)) (f : Plane → ℝ) (p : Plane → Plane) : Prop :=
  ∃ (w : Plane → ℝ) (m : Plane → Plane) (g : Plane → ℝ)
    (dw : ∀ q ∈ body v z, HasFDerivAt w (cot (m q)) q)
    (dm : ∀ q ∈ body v z, ContDiffAt ℝ ∞ m q)
    (dc : ∀ q ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ m) q),
    let V := Weight.asBarrier v F z w m hv dw dm dc height T.compact
    V.ψ = f ∧ V.q = p ∧ ContDiff ℝ ∞ g ∧ EqOn g w (body v z) ∧
    ∀ q ∈ body v z, HasFDerivAt g (cot (m q)) q

/-- Read the actual reconstructed potential and gradient. Retain the path-specific
right hand side including the original and incremental scalar constants. -/
def Recovered (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (T : PathData (body v z) f₀ p₀)
    (j : Route) (t c : ℝ) (f : Plane → ℝ) (p : Plane → Plane) : Prop :=
  Labelled height hv T.target f p ∧
  (∀ x, 0 < jacobian p x) ∧ Function.Injective p ∧ range p = interior (body v z) ∧
  (∫ x, (f x - f₀ x) * jacobian p₀ x) = 0 ∧
  ∀ x, Real.log (jacobian p x / jacobian p₀ x) =
    (match j with
    | .first => t * ricci f₀ p₀ x
    | .second => Real.log (9 * Real.exp (-3 * f₀ x) / jacobian p₀ x) - 3*t*(f x - f₀ x)) + c

theorem geometry (H : Genuine v z A) (h : OpenAt height hv T A α k f p j t c) :
    ∃ u : ℝ → A.TwoSpace α × ℝ, u 0 = 0 ∧ ContinuousAt u 0 ∧
      ∀ᶠ e in 𝓝[permitted j t] 0,
      let w := (u e).1
      t+e ∈ allowed j ∧ ContDiffAt ℝ ∞ u e ∧
      (∀ i, ContDiffOn ℝ ∞ (jetValue w ∘ A.proj i) (A.U i)) ∧
      (∃ v' : Plane → ℝ, ContDiff ℝ ∞ v' ∧ EqOn v' (jetValue w) (body v z)) ∧
      (∫ x, jetValue w (p x) ∂jacMeasure p₀) = 0 ∧
      Recovered height hv T j (t+e) (c+(u e).2) (fun x => f x + jetValue w (p x))
        (move (displacement v F z k w) ∘ p) := by
  obtain ⟨_,_,_,_,_,_,_,hI,_,_,_,u,hu,hs⟩ := h
  obtain ⟨_,_,_,h0,hc,_⟩ := hu
  refine ⟨u,h0,hc,?_⟩
  filter_upwards [hs] with e he
  intro w
  obtain ⟨ht,hsm,_,hn,_,hr⟩ := he
  obtain ⟨hl,hw,P,hN,hE,hR⟩ := hr
  obtain ⟨l,m,dl,dm,dc,hf,hp,g,hg,heq,hd⟩ := hR.ambient H
  refine ⟨ht,hsm,hl,hw,(hI.2.2.2.1 w).symm.trans hn,
    ⟨l,m,g,dl,dm,dc,hf,hp,hg,heq,hd⟩,P.det_pos,P.injective,P.image T.target,hN,?_⟩
  cases j <;> exact hE

#print axioms geometry

/-- At the start of either path, give a solution at a genuinely positive
parameter. This uses a relative neighborhood and excludes the base point. -/
theorem positive_parameter (H : Genuine v z A) (h : OpenAt height hv T A α k f p j 0 0) :
    ∃ e ∈ Ioo (0:ℝ) 1, ∃ d f' p', Recovered height hv T j e d f' p' := by
  obtain ⟨u,_,_,hs⟩ := geometry H h
  have hm : permitted j 0 ∈ 𝓝[>] (0:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with e he ht
    change 0 < e at he
    change e < 1 at ht
    change 0 + e ∈ allowed j
    rw [zero_add]
    cases j
    · exact ⟨he.le,ht.le⟩
    · exact ⟨he.le,ht⟩
  have hle : 𝓝[>] (0:ℝ) ≤ 𝓝[permitted j 0] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hm)
  obtain ⟨e,he,h₁,h₂⟩ := ((hs.filter_mono hle).and
    (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e ∧ e < 1 from
      (show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)))).exists
  have hr := he.2.2.2.2.2
  rw [zero_add,zero_add] at hr
  exact ⟨e,⟨h₁,h₂⟩,(u e).2,_,_,hr⟩

theorem polygon (h : PolygonOpenness height hv z) :
    ∃ (f₀ : Plane → ℝ) (p₀ : Plane → Plane) (T : PathData (body v z) f₀ p₀)
      (e : ℝ), e ∈ Ioo (0:ℝ) 1 ∧
      ∃ d f' p', Recovered height hv T .first e d f' p' := by
  obtain ⟨I,hI,A,H,f₀,p₀,D,_,_,_,ha⟩ := h
  obtain ⟨e,he,hs⟩ := positive_parameter H (ha (1/2) (by norm_num) (by norm_num)).1
  exact ⟨f₀,p₀,D,e,he,hs⟩

theorem pentagon_actual :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
    ∃ (f₀ : Plane → ℝ) (p₀ : Plane → Plane)
      (T : PathData (body PentagonToric.ray z) f₀ p₀)
      (e : ℝ), e ∈ Ioo (0:ℝ) 1 ∧
      ∃ d f' p', Recovered PentagonToric.height_one GoodCone.Pentagon.dual_eq T .first e d f' p' := by
  obtain ⟨z,hz,_,h⟩ := pentagon_open
  exact ⟨z,hz,polygon h⟩

theorem hexagon_actual :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
    ∃ (f₀ : Plane → ℝ) (p₀ : Plane → Plane)
      (T : PathData (body HexagonToric.ray ![1,3*a]) f₀ p₀)
      (e : ℝ), e ∈ Ioo (0:ℝ) 1 ∧
      ∃ d f' p', Recovered HexagonToric.height_one GoodCone.Hexagon.dual_eq T .first e d f' p' := by
  obtain ⟨a,ha,he,hz,_,h⟩ := hexagon_open
  exact ⟨a,ha,he,hz,polygon h⟩

#print axioms positive_parameter
#print axioms polygon
#print axioms pentagon_actual
#print axioms hexagon_actual

/-- Isolate signs and shifts as mathematical observables. In the zero-shift case
the free scalar is fixed by integration against the actual polygon volume. -/
def Response (v : ι → Vec) (F : Fan ι) (z : Plane) (A : Cover I Z4 Plane)
    (α : ℝ) (k p : Plane → Plane) (r : ℝ) (source : Plane → ℝ) : Prop :=
  ∃ (L : A.TwoSpace α →L[ℝ] A.ZeroSpace α)
    (a : A.TwoSpace α) (g : A.ZeroSpace α)
    (u : ℝ → A.TwoSpace α × ℝ),
    let V := deriv u 0
    GeometricOperator v F z k α L ∧
    (∀ x, descend g (p x) = source x) ∧
    u 0 = 0 ∧ (∀ᶠ e in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ u e) ∧
    L V.1 + r • A.inclusion α V.1 - V.2 • A.inclusion α a = -g ∧
    (r = 0 → V.2 = -(∫ q in body v z, descend (-g) q) / volume.real (body v z))

theorem response (h : OpenAt height hv T A α k f p j t c) :
    Response v F z A α k p (Continuation.slope j * t) (parameter j f f₀ p₀) := by
  obtain ⟨L,_,_,a,g,_,_,u,hL,hg,_,_,_,_,h0,_,hs,_,_,_,hd,_,_,hc⟩ := tangent h
  exact ⟨L,a,g,u,hL,hg,h0,hs.mono fun _ he => he.1,hd,hc⟩

section Submitted
variable [Nonempty ι] (hz : z ∈ interior F.body)
    (H : Genuine v z A) (ha : 0 < α) (hl : α < 1)
    (hr : EntropyReference height hv T.target f₀ p₀)
    (h : Plane → ℝ) (κ : Plane → Plane)
    (dh : ∀ q ∈ body v z, HasFDerivAt h (cot (κ q)) q)
    (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ κ q)
    (hd : ∀ q ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ κ) q)

include hz H ha hl hr in
theorem first_shift (b : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let U := Weight.asBarrier v F z h κ hv dh dk hd height T.target.compact
    Normalized (fun x => U.ψ x - b) f₀ p₀ → First f₀ U.q p₀ t c →
    Response v F z A α κ U.q 0 (fun x => -ricci f₀ p₀ x) := by
  intro U hn he
  have hx := smooth_admissible_open height hv hz T h κ dh dk hd H ha hl hr
    .first b t c ht hn he
  have hh := response hx
  rw [Continuation.slope,zero_mul] at hh
  exact hh

include hz H ha hl hr in
theorem positive_shift (b : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    let U := Weight.asBarrier v F z h κ hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    Normalized f f₀ p₀ → Equation f f₀ U.q p₀ t c →
    0 < 3*t ∧ Response v F z A α κ U.q (3*t) (fun x => 3 * (f x - f₀ x)) := by
  intro U f hn he
  have hx := smooth_admissible_open height hv hz T h κ dh dk hd H ha hl hr
    .second b t c (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩) hn he
  exact ⟨mul_pos (by norm_num) ht.1,response hx⟩

include hz H ha hl hr in
theorem at_supplied_endpoint (b : ℝ) :
    let U := Weight.asBarrier v F z h κ hv dh dk hd height T.target.compact
    let f := fun x => U.ψ x - b
    Normalized f f₀ p₀ → First f₀ U.q p₀ 1 c →
    c = 0 ∧ Equation f f₀ U.q p₀ 0 0 ∧
    Response v F z A α κ U.q 0 (fun x => 3 * (f x - f₀ x)) ∧
    ∃ e ∈ Ioo (0:ℝ) 1, ∃ d f' p', Recovered height hv T .second e d f' p' := by
  intro U f hn he
  obtain ⟨hc,hE,hx⟩ := (supplied_stages height hv hz T hr H ha hl h κ dh dk hd b hn).2.1 c he
  have hh := response hx
  rw [mul_zero] at hh
  exact ⟨hc,hE,hh,positive_parameter H hx⟩

#print axioms response
#print axioms first_shift
#print axioms positive_shift
#print axioms at_supplied_endpoint
end Submitted

end PolarVolumes.LocalLift.EConsumer
