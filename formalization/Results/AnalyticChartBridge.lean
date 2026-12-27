import Results.AnalyticChartLift
import Results.RadialSmooth
import Results.MomentBridge
import Mathlib.Geometry.Manifold.Diffeomorph

noncomputable section
namespace PolarVolumes.Analytic
open Reduction Moment Set
open PentagonToric (Vec)
open scoped ContDiff Topology Manifold Classical
variable {ι : Type} [Fintype ι] {v : ι → Vec}
abbrev M := Radial.ConeModel

def mk (x : coneShell v) : Punctured v :=
  Quotient.mk (Setoid.ker (coneProjection v)) x

theorem product_mk (x : coneShell v) :
    Radial.product v (mk x) = (Real.log (radius v x).val,π v (Reduction.normalize v x)) := by
  rw [Real.log_of_pos (radius_pos v x)]
  rfl

theorem product_inflate (r : ℝ) (x : shell v) :
    Radial.product v (mk (inflate v (⟨Real.exp r,Real.exp_pos _⟩,x))) = (r,π v x) := by
  rw [product_mk,radius_inflate,normalize_inflate]
  simp

def agrees (e : Punctured v ≃ₜ target v) : Prop :=
  ∀ x : coneShell v, (e (mk x)).val = mono v x.val

variable (e : Punctured v ≃ₜ target v) (he : agrees e)
    (p : Reduction.Patch v) (s : Splitting v) (d : Link v) (a : Reduction.Patch.U)

def linkAt (y : M) := (p.localChart s d a).symm y.2
def liftAt (p : Reduction.Patch v) (s : Splitting v) (a : Reduction.Patch.U) (y : M) :=
  stretch (Real.exp y.1) (p.pull s (Reduction.Patch.fromCoord a y.2))

include he in
theorem eval_forward (y : M) (hy : y.2 ∈ (p.localChart s d a).target) :
    (e ((Radial.product v).symm (y.1,linkAt p s d a y))).val = mono v (liftAt p s a y) := by
  let q := Reduction.Patch.fromCoord a y.2
  have hq : q ∈ p.target := hy.2
  let x := rotate v (s.lift (Reduction.Patch.axis p.w q.2.2)) (p.base q hq)
  have hl : linkAt p s d a y = π v x := by
    change p.write s d q = _
    rw [Reduction.Patch.write,dite_eq_left hq]
  rw [hl,← product_inflate,Homeomorph.symm_apply_apply,he]
  rfl

theorem lift_smooth (hs : Reduction.Patch.SmoothS s)
    (y : M) (hy : y.2 ∈ (p.localChart s d a).target) :
    ContDiffAt ℝ ∞ (liftAt p s a) y := by
  let f := fun y : M => Reduction.Patch.fromCoord a y.2
  have hw : Reduction.Patch.PD y (fun t => (f t).2.2) :=
    (Stereo.encode a).contDiffAt.comp y
      (show ContDiffAt ℝ ∞ (fun t : M => t.2.2.2) y by fun_prop)
  have hz := p.smooth_pull s hs f (show f y ∈ p.target from hy.2)
    (show ContDiffAt ℝ ∞ (fun t : M => t.2.1) y by fun_prop)
    (show ContDiffAt ℝ ∞ (fun t : M => t.2.2.1) y by fun_prop) hw
  apply contDiffAt_pi.mpr
  intro k
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y
    (show ContDiffAt ℝ ∞ (fun t : M => Real.exp t.1) y by fun_prop)).mul (hz k)

variable (P : Patch v)

include he in
theorem forward (hs : Reduction.Patch.SmoothS s)
    (y : M) (hy : y.2 ∈ (p.localChart s d a).target)
    (hP : e ((Radial.product v).symm (y.1,linkAt p s d a y)) ∈ P.source) :
    ContDiffAt ℝ ∞ (fun t : M => P.read (e ((Radial.product v).symm
      (t.1,linkAt p s d a t)))) y := by
  let g := fun t : M => e ((Radial.product v).symm (t.1,linkAt p s d a t))
  have hm (b : Toric.lattice v) : ContDiffAt ℝ ∞ (fun t => (g t).val b) y := by
    have hz := contDiffAt_pi.mp (lift_smooth p s d a hs y hy)
    have h : ContDiffAt ℝ ∞ (fun t : M => mono v (liftAt p s a t) b) y :=
      contDiffAt_prod (f := fun i y => (liftAt p s a y i) ^ (Toric.ev (v i) b.val).toNat)
        (fun i _ => (hz i).pow _)
    apply h.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually ((p.localChart s d a).open_target.eventually_mem hy)]
      with t ht
    exact congrFun (eval_forward e he p s d a t ht) b
  have hr (b : Toric.Std) : ContDiffAt ℝ ∞ (fun t => P.ratio b (g t).val) y := by
    simp only [Patch.ratio,div_eq_mul_inv]
    exact (hm (P.exponent b)).mul (((hm P.w).pow (P.powers b)).inv
      (pow_ne_zero _ (show (g y).val P.w ≠ 0 from hP)))
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hr _
  · exact hr _
  · exact hm _

variable (B : BasisData v)

theorem smooth_length : ContDiff ℝ ∞ (lengthSq (ι := ι)) := by
  exact ContDiff.sum (f := fun i x => squared x i) fun i _ =>
    contDiff_pi.mp (squared_smooth.of_le le_top) i

include he B in
theorem backward (z:W) (hz:z∈cylinder)
    (hq : (Radial.product v (e.symm (P.write z))).2 ∈ (p.localChart s d a).source) :
    ContDiffAt ℝ ∞ (fun y:W => ((Radial.product v (e.symm (P.write y))).1,
      p.localChart s d a (Radial.product v (e.symm (P.write y))).2)) z := by
  obtain ⟨L,hL,h⟩ := P.local_lift B z hz
  let r := fun y => Real.sqrt (lengthSq (L y))
  let n := fun y => stretch (r y)⁻¹ (L y)
  have hx := h.self_of_nhds
  have hp := lengthSq_pos (x:=L z) hx.1.2
  have hr : ContDiffAt ℝ ∞ r z := (smooth_length.contDiffAt.comp z hL).sqrt hp.ne'
  have hrn : r z ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hn (k:ι) : ContDiffAt ℝ ∞ (fun y => n y k) z :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp z (hr.inv hrn)).mul (contDiffAt_pi.mp hL k)
  let u := fun y => Radial.product v (e.symm (P.write y))
  have hu : ContinuousAt u z := (Radial.product v).continuous.continuousAt.comp <|
    e.symm.continuous.continuousAt.comp (P.chart.symm.continuousAt hz)
  have id (y:W) (hy : L y ∈ coneShell v) (hm:mono v (L y)=(P.write y).val) :
      u y = (Real.log (r y),π v (Reduction.normalize v (⟨L y,hy⟩:coneShell v))) := by
    have e' : e.symm (P.write y) = mk (⟨L y,hy⟩:coneShell v) := by
      apply e.symm_apply_eq.mpr
      exact Subtype.ext (hm.symm.trans (he ⟨L y,hy⟩).symm)
    unfold u
    rw [e',product_mk]
    rfl
  have hq' : (u z).2 ∈ p.source := hq.1
  have hz' : ∀ k,k≠p.i → k≠p.j → n z k ≠ 0 := by
    have ht := hq'
    rw [id z hx.1 hx.2] at ht
    exact (p.source_mk _).mp ht
  have hd (y:W) (hy : L y ∈ coneShell v) (hm:mono v (L y)=(P.write y).val)
      (ha:(u y).2 ∈ p.source) : p.read (u y).2 = p.project (n y) := by
    rw [id y hy hm] at ha ⊢
    exact p.read_mk _ ((p.source_mk _).mp ha)
  obtain ⟨h1,h2,h3⟩ := p.smooth_project n hn hz'
  have ha : (p.read (u z).2).2.2 ∈ (Stereo.chart a).source := hq.2.2.2
  rw [hd z hx.1 hx.2 hq'] at ha
  have h4 := Stereo.decode a (fun y => (p.project (n y)).2.2) z ha h3
  apply ((hr.log hrn).prodMk (h1.prodMk (h2.prodMk h4))).congr_of_eventuallyEq
  filter_upwards [h,hu.snd.eventually (p.open_source.eventually_mem hq')] with y hy hq''
  have J := hd y hy.1 hy.2 hq''
  exact Prod.ext (congrArg (@Prod.fst ℝ (Link v)) (id y hy.1 hy.2)) (congrArg (Reduction.Patch.phaseChart a) J)

include he in
theorem bridge_smooth (h : Reduction.Patch.Covering s) (hs : Reduction.Patch.SmoothS s)
    (cov : Patch.Covering v) (B : BasisData v) :
    letI := Reduction.Patch.coordSpace s h
    letI := Radial.charts v
    letI := Patch.analyticSpace cov
    ∃ E : Diffeomorph 𝓘(ℝ,M) 𝓘(ℝ,W) (Punctured v) (target v) ∞,
      ∀ x : coneShell v, (E (mk x)).val = mono v x.val := by
  let _ := Reduction.Patch.coordSpace s h
  let _ := Radial.charts v
  let _ := Patch.analyticSpace cov
  refine ⟨{toEquiv:=e.toEquiv,contMDiff_toFun:=?_,contMDiff_invFun:=?_},he⟩
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨e.continuous.continuousAt,?_⟩
    let xx := Radial.product v x
    let p := (h xx.2).choose
    let a := (p.read xx.2).2.2
    let y : M := (xx.1,p.localChart s xx.2 a xx.2)
    let P := (cov (e x)).choose
    have hx : xx.2 ∈ (p.localChart s xx.2 a).source :=
      ⟨(h xx.2).choose_spec,Set.mem_univ _,Set.mem_univ _,Stereo.centered _⟩
    have hy : y.2 ∈ (p.localChart s xx.2 a).target := (p.localChart s xx.2 a).map_source hx
    have hP : e ((Radial.product v).symm (y.1,linkAt p s xx.2 a y)) ∈ P.source := by
      change e ((Radial.product v).symm (xx.1,
        (p.localChart s xx.2 a).symm (p.localChart s xx.2 a xx.2))) ∈ _
      rw [(p.localChart s xx.2 a).left_inv hx, Prod.eta]
      unfold xx
      rw [Homeomorph.symm_apply_apply]
      exact (cov (e x)).choose_spec
    exact (forward e he p s xx.2 a P hs y hy hP).contDiffWithinAt
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨e.symm.continuous.continuousAt,?_⟩
    let xx := Radial.product v (e.symm x)
    let p := (h xx.2).choose
    let a := (p.read xx.2).2.2
    let P := (cov x).choose
    let z := P.read x
    have hz : z ∈ cylinder := P.chart.map_source (cov x).choose_spec
    have hq : (Radial.product v (e.symm (P.write z))).2 ∈ (p.localChart s xx.2 a).source := by
      unfold z
      rw [P.write_read x (cov x).choose_spec]
      exact ⟨(h xx.2).choose_spec,Set.mem_univ _,Set.mem_univ _,Stereo.centered _⟩
    exact (backward e he p s xx.2 a P B z hz hq).contDiffWithinAt

theorem pentagon_bridge :
    ∃ E : Diffeomorph 𝓘(ℝ,M) 𝓘(ℝ,W) (Punctured PentagonToric.ray) (target PentagonToric.ray) ∞,
      ∀ x : coneShell PentagonToric.ray, (E (mk x)).val = mono PentagonToric.ray x.val := by
  obtain ⟨e,he⟩ := bridgeP
  exact bridge_smooth e he pentagon Reduction.Patch.Pentagon.covered Reduction.Patch.p_smooth
    Patch.Pentagon.covered pentagonData

theorem hexagon_bridge :
    ∃ E : Diffeomorph 𝓘(ℝ,M) 𝓘(ℝ,W) (Punctured HexagonToric.ray) (target HexagonToric.ray) ∞,
      ∀ x : coneShell HexagonToric.ray, (E (mk x)).val = mono HexagonToric.ray x.val := by
  obtain ⟨e,he⟩ := bridgeH
  exact bridge_smooth e he hexagon Reduction.Patch.Hexagon.covered Reduction.Patch.h_smooth
    Patch.Hexagon.covered hexagonData

end PolarVolumes.Analytic
