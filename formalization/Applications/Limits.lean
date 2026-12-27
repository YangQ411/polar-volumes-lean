import Results
noncomputable section
namespace PolarVolumes.LocalLift.GConsumer
open ConeHessian Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel RadialJet Continuation Label
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Finite I] [Nonempty ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane} {φ : Plane → ℝ} {q : Plane → Plane}
    (ht : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)
    (T : PathData (body v z) φ q) {A : Cover I Z4 Plane}
    (H : Genuine v z A) (hr : EntropyReference ht hv T.target φ q)
    (hm : PositiveEstimates ht hv T) (hj : Junction ht hv T A)

omit [Finite I] [Nonempty ι] in
include hj in
theorem common_zero :
    ∃ f p, Primal (body v z) f p ∧ Normalized f φ q ∧
      First φ p q 1 0 ∧ Equation f φ p q 0 0 ∧ Reconstructed ht hv T.target f p ∧
      ∀ x, jacobian p x = 9 * Real.exp (-3 * φ x) := by
  obtain ⟨f,p,h,n,i,e,r,_⟩ := hj
  refine ⟨f,p,h,n,i,e,r,fun x => ?_⟩
  simpa [Sublevel.path,neg_mul] using deshift h T.reference e x

omit [Finite I] [Nonempty ι] in
include hj in
theorem start_samples :
    (0:ℝ) ∈ pathIISet ht hv T ∧ ∃ b ∈ Ioo (0:ℝ) 1,
      PathIISolved ht hv T b ∧ PathIISolved ht hv T (b/2) := by
  obtain ⟨b,hb,u⟩ := path_II_initial_interval ht hv T hj
  exact ⟨⟨⟨le_rfl,zero_le_one⟩,path_II_start ht hv T hj⟩,b,hb,
    (u ⟨hb.1.le,le_rfl⟩).2,(u ⟨(half_pos hb.1).le,(half_lt_self hb.1).le⟩).2⟩

include hz H hr in
theorem restart {t : ℝ} (hu : t ∈ Ico (0:ℝ) 1) (hs : PathIISolved ht hv T t) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Ico (0:ℝ) 1, |x - t| < d →
      ∃ f p c, Primal (body v z) f p ∧ Normalized f φ q ∧ Equation f φ p q x c ∧
        Reconstructed ht hv T.target f p ∧ range p = interior (body v z) := by
  have h := path_II_relatively_open ht hv hz T H (α:=1/3) (by norm_num) (by norm_num) hr hu hs
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨d,hd,fun x hx hy => ?_⟩
  have hb : x ∈ Metric.ball t d := by rwa [Metric.mem_ball,Real.dist_eq]
  obtain ⟨f,p,c,hp,hn,he,hR⟩ := hd' ⟨hb,hx⟩
  exact ⟨f,p,c,hp,hn,he,hR,hp.image T.target⟩

omit [DecidableEq ι] [Nonempty ι] in
include hm in
theorem uniform_strip {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) 1) :
    ∃ M D B R : ℝ, 0 < B ∧ 0 < R ∧
    ∀ t ∈ Ico δ 1, ∀ c f p,
      Primal (body v z) f p → Normalized f φ q → Equation f φ p q t c →
      Reconstructed ht hv T.target f p →
      |c| ≤ D ∧ Gap.Trace.Estimate f φ B R ∧ ∀ x, |f x - φ x| ≤ M ∧
        jacobian p x / jacobian q x ∈ Icc (Real.exp (-(2*D))) (Real.exp (2*D)) := by
  obtain ⟨M,D,B,R,hB,hR,_,he⟩ := hm δ hδ
  refine ⟨M,D,B,R,hB,hR,?_⟩
  intro t h c f p hp hn eq rr
  obtain ⟨⟨hc,hb⟩,he'⟩ := he t c f p h hp hn eq rr
  exact ⟨hc,he',fun x => ⟨(hb x).1,(hb x).2⟩⟩

omit [Nonempty ι] in
include H hr hm in
/-- Use a nonconstant sequence starting at zero and never attaining the positive limit. -/
theorem approach_scaled {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    (seq : ∀ n, PathIISolved ht hv T (s * approachOne n)) :
    PathIISolved ht hv T s := by
  have l : Tendsto (fun n => s * approachOne n) atTop (𝓝 s) := by
    simpa only [mul_one] using (tendsto_const_nhds (x:=s)).mul approach_one.1
  refine path_II_positive_limit ht hv T H hr hm hs l (fun n => ⟨?_,seq n⟩)
  have h := approach_one.2 n
  exact ⟨mul_nonneg hs.1.le h.1,lt_of_le_of_lt (mul_le_of_le_one_left h.1 hs.2) h.2⟩

include hz H hr hm hj in
theorem positive_midpoint :
    ∃ f p c, Primal (body v z) f p ∧ Normalized f φ q ∧ Equation f φ p q (1/2) c ∧
      Reconstructed ht hv T.target f p ∧
      ∀ x, jacobian p x = 9 * Real.exp (c - 3 * ((f x + φ x)/2)) := by
  have hs : (1/2:ℝ) ∈ Ioc (0:ℝ) 1 := by constructor <;> norm_num
  have seq (n : ℕ) : PathIISolved ht hv T ((1/2) * approachOne n) := by
    have h := approach_one.2 n
    exact path_II_below_one ht hv hz T H hr hm hj _
      ⟨mul_nonneg hs.1.le h.1,lt_of_le_of_lt (mul_le_of_le_one_left h.1 hs.2) h.2⟩
  obtain ⟨f,p,c,hp,hn,he,r⟩ := approach_scaled ht hv T H hr hm hs seq
  refine ⟨f,p,c,hp,hn,he,r,fun x => ?_⟩
  rw [deshift hp T.reference he, show Sublevel.path f φ (1/2) x = (f x + φ x)/2 by
    unfold Sublevel.path; ring]

include hz H hr hm hj in
theorem solve_from_below :
    ∃ f p c, Primal (body v z) f p ∧ Normalized f φ q ∧ Equation f φ p q 1 c ∧
      Reconstructed ht hv T.target f p ∧ ∃ D, TerminalPair ht hv hz T f p c D := by
  have sq (n : ℕ) : PathIISolved ht hv T (1 * approachOne n) := by
    rw [one_mul]
    exact path_II_below_one ht hv hz T H hr hm hj _ (approach_one.2 n)
  obtain ⟨f,p,c,h,n,e,r⟩ := approach_scaled ht hv T H hr hm ⟨zero_lt_one,le_rfl⟩ sq
  exact ⟨f,p,c,h,n,e,r,path_II_convert ht hv hz T H h n e r⟩

include hz H hr hm hj in
theorem exact_set (t : ℝ) :
    t ∈ pathIISet ht hv T ↔ 0 ≤ t ∧ t ≤ 1 := by
  rw [(path_II_global_existence ht hv hz T H hr hm hj).1]
  exact Iff.rfl

variable {f : Plane → ℝ} {p : Plane → Plane} {c : ℝ} {D : Label.Data v F z}
    (u : TerminalPair ht hv hz T f p c D)

omit [DecidableEq ι] in
include u in
theorem normalized_and_shifted :
    (∫ x, (f x - φ x) * jacobian q x) = 0 ∧
    Equation f φ p q 1 c ∧ Equation (fun x => f x - c/3) φ p q 1 0 ∧
    Reconstructed ht hv T.target (fun x => f x - c/3) p ∧
    ∀ x, jacobian p x = 9 * Real.exp (c - 3 * f x) ∧
      jacobian p x = 9 * Real.exp (-3 * (f x - c/3)) :=
  ⟨u.normalized,u.equation,u.shiftedEquation,u.shiftedReconstructed,
    fun x => ⟨u.density x,u.shiftedDensity x⟩⟩

omit [DecidableEq ι] in
include u in
theorem rescaled_equation :
    let S := D.primal hz hv ht
    range S.q = interior (body v z) ∧
    ∀ x, S.q x = p ((1/3:ℝ) • x) ∧
      (S.H x).det = Real.exp (c - 3 * f ((1/3:ℝ) • x)) ∧
      ∀ a : Plane, a ≠ 0 → 0 < dot (step (S.H x) a) a := by
  let S := D.primal hz hv ht
  refine ⟨S.target,fun x => ⟨u.gradientScale x,?_,S.positive x⟩⟩
  change (S.H x).det = _
  rw [S.equation, show S.ψ x = _ from u.psi x, neg_sub]

omit [DecidableEq ι] in
include u in
theorem smooth_label :
    Label.Regular v F z D.h D.k ∧
    ∀ y ∈ body v z, entropy v z y + D.h y =
      3 * Input.dual (fun x => f x - c/3) y ∧
      ∀ᶠ x in 𝓝 y, ContDiffAt ℝ ∞ D.h x ∧ ContDiffAt ℝ ∞ D.k x ∧
        HasFDerivAt D.h (cot (D.k x)) x := by
  refine ⟨u.regular,fun y hy => ⟨?_,D.smooth y hy⟩⟩
  rw [u.shiftedDual y hy,u.labelled y hy]
  ring

omit [DecidableEq ι] in
include u in
theorem compact_density :
    ∀ y ∈ interior (body v z),
      (fderiv ℝ (G v F z D.k) y).det =
        Real.exp (dot (G v F z D.k y) y - (3 * Input.dual f y + c)) := by
  intro y hy
  rw [D.equation y hy,u.labelled y (interior_subset hy)]

omit [DecidableEq ι] in
include u in
theorem cone_density :
    let S := D.primal hz hv ht
    S.grad = p ∧ range (gradient (ConeHessian.cone z S.potential)) =
      interior (GoodCone.dual v) ∧
    ∀ x, (ConeHessian.hessian (ConeHessian.cone z S.potential) x).det = Real.exp (x 2) := by
  refine ⟨u.grad,?_⟩
  rw [u.potential]
  exact ⟨u.coneImage,u.coneDensity⟩

/-- All inputs are supplied by the same center and one entropy reference.
The last conjunction exposes the compact, transverse and chart interfaces. -/
def Downstream (z : Plane) : Prop :=
  ∃ (hz : z ∈ interior F.body) (φ : Plane → ℝ) (q : Plane → Plane)
    (T : PathData (body v z) φ q), EntropyReference ht hv T.target φ q ∧
    (∃ f p, Normalized f φ q ∧ First φ p q 1 0 ∧ Equation f φ p q 0 0 ∧
      Reconstructed ht hv T.target f p) ∧
    (∃ f p c, Primal (body v z) f p ∧ Normalized f φ q ∧ Equation f φ p q (1/2) c ∧
      Reconstructed ht hv T.target f p ∧
      ∀ x, jacobian p x = 9 * Real.exp (c - 3 * ((f x + φ x)/2))) ∧
    (∀ t ∈ Icc (0:ℝ) 1, PathIISolved ht hv T t) ∧
    ∃ (f : Plane → ℝ) (p : Plane → Plane) (c : ℝ) (D : Label.Data v F z), TerminalPair ht hv hz T f p c D ∧
      Equation f φ p q 1 c ∧ Normalized f φ q ∧ Equation (fun x => f x - c/3) φ p q 1 0 ∧
      Label.Regular v F z D.h D.k ∧
      (∀ y ∈ interior (body v z), (fderiv ℝ (G v F z D.k) y).det =
        Real.exp (dot (G v F z D.k y) y - (3 * Input.dual f y + c))) ∧
      let S := D.primal hz hv ht
      S.potential = (fun x => f x - c/3) ∧ S.grad = p ∧
      (∀ x, S.ψ x = 3 * f ((1/3:ℝ) • x) - c) ∧
      (∀ x, (S.H x).det = Real.exp (c - 3 * f ((1/3:ℝ) • x))) ∧
      range S.q = interior (body v z) ∧ Analytic.Patch.ChartConclusion v z S

theorem apply_interface (a : PolygonPathII ht hv z)
    (chart : ∀ (h : z ∈ interior F.body) (d : Label.Data v F z),
      Analytic.Patch.ChartConclusion v z (d.primal h hv ht)) :
    Downstream ht hv z := by
  obtain ⟨hz,J,hJ,A,H,φ,q,T,hr,_,hj,_,hm,_,allT,_⟩ := a
  obtain ⟨g,r,_,n0,i0,e0,k0,_⟩ := common_zero ht hv T hj
  obtain ⟨f,p,c,_,n,e,_,D,u⟩ := solve_from_below ht hv hz T H hr hm hj
  obtain ⟨im,he⟩ := rescaled_equation ht hv hz T u
  exact ⟨hz,φ,q,T,hr,⟨g,r,n0,i0,e0,k0⟩,positive_midpoint ht hv hz T H hr hm hj,
    allT,f,p,c,D,u,e,n,u.shiftedEquation,u.regular,compact_density ht hv hz T u,
    u.potential,u.grad,u.psi,fun x => (he x).2.1,im,chart hz D⟩

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem pentagon :
    ∃ z, Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
      ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) ∧
      Downstream PentagonToric.height_one GoodCone.Pentagon.dual_eq z := by
  obtain ⟨z,hz,m,s⟩ := pentagon_path_II_endpoint
  exact ⟨z,hz,m,apply_interface _ _ s (fun h d => (Analytic.Patch.pentagon_chart h d).1)⟩

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem hexagon :
    ∃ a ∈ Ioo (0:ℝ) 1, HexagonExact.poly a = 0 ∧
      Comparison.Statement HexagonFan.fan ![1,3*a] 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*a,3] ∧
      Downstream HexagonToric.height_one GoodCone.Hexagon.dual_eq ![1,3*a] := by
  obtain ⟨a,ha,ha',hz,m,s⟩ := hexagon_path_II_endpoint
  exact ⟨a,ha,ha',hz,m,apply_interface _ _ s (fun h d => (Analytic.Patch.hexagon_chart h d).1)⟩

#print axioms common_zero
#print axioms start_samples
#print axioms restart
#print axioms uniform_strip
#print axioms approach_scaled
#print axioms positive_midpoint
#print axioms solve_from_below
#print axioms exact_set
#print axioms normalized_and_shifted
#print axioms rescaled_equation
#print axioms smooth_label
#print axioms compact_density
#print axioms cone_density
#print axioms apply_interface
#print axioms pentagon
#print axioms hexagon
end PolarVolumes.LocalLift.GConsumer
