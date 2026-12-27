import Results.LinkSmooth
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open scoped ContDiff Manifold Topology
namespace PolarVolumes.Reduction.Patch
open Set
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] {v : ι → Vec} (p : Patch v)
abbrev R3 := Fin 3 → ℝ

def wrap (x : R3) : T := fun i => (x i : U)
def action (s : Splitting v) (x : R3 × Link v) := s.act (wrap x.1) x.2

theorem wrap_cont : Continuous wrap := by
  unfold wrap
  fun_prop

theorem action_cont (s : Splitting v) : Continuous (action s) :=
  s.act_cont.comp ((wrap_cont.comp continuous_fst).prodMk continuous_snd)

theorem act_source (s : Splitting v) (q : Link v) (t : T) :
    s.act t q ∈ p.source ↔ q ∈ p.source := by
  have h (r : Link v) (u : T) (hr : r ∈ p.source) : s.act u r ∈ p.source := by
    obtain ⟨x,hx,rfl⟩ := hr
    exact (p.source_mk _).mpr (p.patch_rotate _ hx (s.lift u))
  refine ⟨fun hr => ?_,h _ _⟩
  simpa only [← s.act_add,neg_add_cancel,s.act_zero] using h _ (-t) hr

theorem act_read (s : Splitting v) (q : Link v) (t : T) (hq : q ∈ p.source) :
    p.read (s.act t q) =
      (exp (p.L t) * (p.read q).1, exp (p.M t) * (p.read q).2.1, p.N t + (p.read q).2.2) := by
  obtain ⟨x,hx,rfl⟩ := hq
  rw [p.read_mk _ hx, Splitting.act, shift_mk,p.read_mk _ (p.patch_rotate _ hx _),
    p.project_rotate _ hx, s.proj]

abbrev W := R3 × Coord

theorem wrap_pd (x : W) (i : Fin 3) : PD x (fun y => wrap y.1 i) := by
  unfold PD wrap exp
  simp only [AddCircle.toCircle_apply_mk,Circle.coe_exp]
  have h : ContDiffAt ℝ ∞ (fun t : W => ((2*Real.pi/1 * t.1 i : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (show ContDiffAt ℝ ∞ (fun t : W => 2*Real.pi/1 * t.1 i) x by fun_prop)
  fun_prop

theorem action_local (s : Splitting v) (hs : SmoothS s) (q : Patch v)
    (d d' : Link v) (a b : U) (y : W)
    (hy : y.2 ∈ (p.localChart s d a).target)
    (hy' : s.act (wrap y.1) ((p.localChart s d a).symm y.2) ∈
      (q.localChart s d' b).source) :
    ContDiffAt ℝ ∞ (fun t : W => q.localChart s d' b
      (s.act (wrap t.1) ((p.localChart s d a).symm t.2))) y := by
  let f := fun t : W => fromCoord a t.2
  let z := fun t => p.pull s (f t)
  let u := fun t : W => wrap t.1
  let r := fun t : W => p.write s d (f t)
  have ht : f y ∈ p.target := hy.2
  have hq : r y ∈ q.source := (q.act_source s _ _).mp hy'.1
  have hb : (q.read (s.act (u y) (r y))).2.2 ∈ (Stereo.chart b).source := hy'.2.2.2
  have hw : PD y (fun t => (f t).2.2) :=
    (Stereo.encode a).contDiffAt.comp y
      (show ContDiffAt ℝ ∞ (fun t : W => t.2.2.2) y by fun_prop)
  have hz (k : ι) : ContDiffAt ℝ ∞ (fun t => z t k) y :=
    p.smooth_pull s hs f ht
      (show ContDiffAt ℝ ∞ (fun t : W => t.2.1) y by fun_prop)
      (show ContDiffAt ℝ ∞ (fun t : W => t.2.2.1) y by fun_prop) hw k
  obtain ⟨he,hn⟩ := p.pull_read s q d (f y) ht hq
  obtain ⟨h₁,h₂,h₃⟩ := q.smooth_project z hz hn
  have ha : PD y (fun t => q.L (u t)) := PD.lin (a := u) (wrap_pd y) _ _
  have hc : PD y (fun t => q.M (u t)) := PD.lin (a := u) (wrap_pd y) _ _
  have hd : PD y (fun t => q.N (u t)) := PD.lin (a := u) (wrap_pd y) _ _
  let g := fun t => q.N (u t) + (q.project (z t)).2.2
  rw [q.act_read s _ _ hq] at hb
  have h₄ := Stereo.decode b g y (by change q.N (u y) + (q.read (p.write s d (f y))).2.2 ∈ _ at hb; rw [he] at hb; exact hb)
    (hd.add h₃)
  unfold PD at ha hc
  apply ((ha.mul h₁).prodMk ((hc.mul h₂).prodMk h₄)).congr_of_eventuallyEq
  have hf : ContinuousAt f y :=
    ((phaseChart a).symm.continuousAt hy.1).comp continuousAt_snd
  have hr : ContinuousAt r y := (p.write_cont s d |>.continuousAt
    (p.open_target.mem_nhds ht)).comp hf
  filter_upwards [hf.eventually (p.open_target.eventually_mem ht),
    hr.eventually (q.open_source.eventually_mem hq)] with t ht' hq'
  have eq : q.read (r t) = q.project (z t) := (p.pull_read s q d (f t) ht' hq').1
  have e := q.act_read s (r t) (u t) hq'
  rw [eq] at e
  exact congrArg (phaseChart b) e

theorem action_smooth (s : Splitting v) (h : Covering s) (hs : SmoothS s) :
    letI := coordSpace s h
    ContMDiff (𝓘(ℝ,R3).prod 𝓘(ℝ,Coord)) 𝓘(ℝ,Coord) ∞ (action s) := by
  let _ := coordSpace s h
  rintro ⟨t,x⟩
  apply contMDiffAt_iff.mpr
  refine ⟨(action_cont s).continuousAt, ?_⟩
  let p := (h x).choose
  let q := (h (s.act (wrap t) x)).choose
  let a := (p.read x).2.2
  let b := (q.read (s.act (wrap t) x)).2.2
  let y : W := (t,p.localChart s x a x)
  have hx : x ∈ (p.localChart s x a).source :=
    ⟨(h x).choose_spec,mem_univ _,mem_univ _,Stereo.centered _⟩
  have hy : y.2 ∈ (p.localChart s x a).target := (p.localChart s x a).map_source hx
  have hy' : s.act (wrap y.1) ((p.localChart s x a).symm y.2) ∈
      (q.localChart s (s.act (wrap t) x) b).source := by
    change s.act (wrap t) ((p.localChart s x a).symm (p.localChart s x a x)) ∈ _
    rw [(p.localChart s x a).left_inv hx]
    exact ⟨(h (s.act (wrap t) x)).choose_spec,mem_univ _,mem_univ _,Stereo.centered _⟩
  exact (p.action_local s hs q x _ a b y hy hy').contDiffWithinAt

theorem pentagon_smooth_action :
    ContMDiff (𝓘(ℝ,R3).prod 𝓘(ℝ,Coord)) 𝓘(ℝ,Coord) ∞ (action pentagon) :=
  action_smooth pentagon Pentagon.covered p_smooth

theorem hexagon_smooth_action :
    ContMDiff (𝓘(ℝ,R3).prod 𝓘(ℝ,Coord)) 𝓘(ℝ,Coord) ∞ (action hexagon) :=
  action_smooth hexagon Hexagon.covered h_smooth

end PolarVolumes.Reduction.Patch
