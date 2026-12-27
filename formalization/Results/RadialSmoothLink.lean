import Results.RadialChart
import Mathlib.Geometry.Manifold.Diffeomorph

noncomputable section
namespace PolarVolumes.Analytic.Section
open Set Moment Toric Area Comparison Transfer
open PentagonToric (Vec)
open Patch (radial)
open Reduction.Patch (U angle Coord phaseChart)
open scoped Classical ContDiff Topology Manifold

variable {ι : Type} [Fintype ι] {v : ι → Vec} {b : Plane} {Φ : target v → ℝ}
    (d : Data b Φ) (hp : ReebSlice.positive v (direction b))
    (hs : ∀ P : Patch v, ∀ z ∈ cylinder, ContDiffAt ℝ ∞ (Φ ∘ P.write) z)
    (P Q : Patch v)

include d hs in
theorem time_smooth (z : W) (hz : z ∈ cylinder) :
    ContDiffAt ℝ ∞ (fun y => time Φ (P.write y)) z :=
  ((contDiffAt_const.mul (hs P z hz)).log (mul_pos (by norm_num : (0:ℝ) < 2)
      (d.pos (P.write z))).ne').div_const 2

def forward (a : U) (t : ℝ × Coord) : target v :=
  (product d) (t.1,(localChart P d hp a).symm t.2)

theorem forward_eq (a : U) (t : ℝ × Coord) :
    forward d hp P a t =
      radial b (t.1 + - time Φ (P.write (coordinate a t.2))) (P.write (coordinate a t.2)) :=
  radial_add _ _ _

include hs in
theorem smooth_out (a : U) (y : ℝ × Coord) (hq : forward d hp P a y ∈ Q.source) :
    ContDiffAt ℝ ∞ (fun t => Q.read (forward d hp P a t)) y := by
  let f := fun t : ℝ × Coord => coordinate a t.2
  have hc : ContDiffAt ℝ ∞ f y := ((coordinate_smooth a).comp contDiff_snd).contDiffAt
  rw [forward_eq] at hq
  have hx : f y ∈ P.overlap Q := ⟨coord_cyl a y.2,(Q.preserves (uniformize_torus _) _).mp hq⟩
  have ht : ContDiffAt ℝ ∞ (P.transition Q) (f y) :=
    (P.analytic_transition Q _ hx).contDiffAt.restrict_scalars ℝ
  have hg : ContDiffAt ℝ ∞ (fun t : ℝ × Coord => t.1 + -time Φ (P.write (f t))) y :=
    contDiffAt_fst.add (((time_smooth d hs P _ hx.1).comp y hc).neg)
  apply ((scale_smooth Q b).contDiffAt.comp y
    (hg.prodMk (ht.comp y hc))).congr_of_eventuallyEq
  have ho : IsOpen (P.overlap Q) := (P.chart.symm.trans Q.chart).open_source
  filter_upwards [hc.continuousAt.eventually (ho.eventually_mem hx)] with t ht'
  rw [forward_eq]
  exact scale_read Q b _ _ ht'.2

include hs in
theorem smooth_in (a : U) (z : W) (hz : z ∈ cylinder)
    (hq : project d (P.write z) ∈ (localChart Q d hp a).source) :
    ContDiffAt ℝ ∞ (fun y : W =>
      (time Φ (P.write y),localChart Q d hp a (project d (P.write y)))) z := by
  have hx : z ∈ P.overlap Q := ⟨hz,(Q.preserves (uniformize_torus _) _).mp hq.1⟩
  let g := fun y => normalize Q b (P.transition Q y)
  have ht : ContDiffAt ℝ ∞ (P.transition Q) z :=
    (P.analytic_transition Q _ hx).contDiffAt.restrict_scalars ℝ
  have hg : ContDiffAt ℝ ∞ g z :=
    (normalize_smooth Q b (P.in_target Q hx)).comp z ht
  have hn : g z 2 ≠ 0 := normalize_cyl Q b (P.in_target Q hx)
  have h₂ := Reduction.Patch.PD.angle (contDiffAt_pi.mp hg 2) hn
  have he (y : W) (hy : y ∈ P.overlap Q) :
      readLevel Q b (project d (P.write y)) = pack (g y) := by
    change pack (Q.read (adjust Q b (radial b _ (P.write y)))) = _
    rw [adjust_radial Q hp (P.write y) hy.2,normalize_read Q b (P.write y) hy.2]
    rfl
  have hc : (readLevel Q b (project d (P.write z))).2.2 ∈ (Stereo.chart a).source :=
    hq.2.2.2
  rw [he z hx] at hc
  have hd := Stereo.decode a (fun t => angle (g t 2)) z hc h₂
  apply (time_smooth d hs P z hz).prodMk
  apply ((contDiffAt_pi.mp hg 0).prodMk ((contDiffAt_pi.mp hg 1).prodMk hd)).congr_of_eventuallyEq
  have ho : IsOpen (P.overlap Q) := (P.chart.symm.trans Q.chart).open_source
  filter_upwards [ho.eventually_mem hx] with y hy
  exact congrArg (phaseChart a) (he y hy)

include hs in
theorem smooth_product (cov : Patch.Covering v) :
    letI := levelSpace d hp cov
    letI := Patch.analyticSpace cov
    ∃ E : Diffeomorph (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Coord)) 𝓘(ℝ,W) (ℝ × level Φ) (target v) ∞,
      (∀ s l, E (s,l) = radial b s l.val) ∧
      ∀ y, E.symm y = (time Φ y,project d y) := by
  let _ := levelSpace d hp cov
  let _ := Patch.analyticSpace cov
  refine ⟨{toEquiv:=(product d).toEquiv,contMDiff_toFun:=?_,contMDiff_invFun:=?_},
    fun _ _ => rfl,fun _ => rfl⟩
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨(product d).continuous.continuousAt,?_⟩
    let P := (cov x.2.val).choose
    let a := (readLevel P b x.2).2.2
    let y := (x.1,localChart P d hp a x.2)
    let Q := (cov ((product d) x)).choose
    have hx : x.2 ∈ (localChart P d hp a).source :=
      ⟨(cov x.2.val).choose_spec,mem_univ _,mem_univ _,Stereo.centered _⟩
    have hq : forward d hp P a y ∈ Q.source := by
      change (product d) (x.1,(localChart P d hp a).symm (localChart P d hp a x.2)) ∈ _
      rw [(localChart P d hp a).left_inv hx,Prod.eta]
      exact (cov ((product d) x)).choose_spec
    exact (smooth_out d hp hs P Q a y hq).contDiffWithinAt
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨(product d).symm.continuous.continuousAt,?_⟩
    let P := (cov x).choose
    let z := P.read x
    let Q := (cov (project d x).val).choose
    let a := (readLevel Q b (project d x)).2.2
    have hz : z ∈ cylinder := P.chart.map_source (cov x).choose_spec
    have hq : project d (P.write z) ∈ (localChart Q d hp a).source := by
      unfold z
      rw [P.write_read x (cov x).choose_spec]
      exact ⟨(cov (project d x).val).choose_spec,mem_univ _,mem_univ _,Stereo.centered _⟩
    exact (smooth_in d hp hs P Q a z hz hq).contDiffWithinAt

theorem target_manifold (cov : Patch.Covering v) :
    letI := Patch.analyticSpace cov
    IsManifold 𝓘(ℝ,W) ∞ (target v) := by
  let _ := Patch.analyticSpace cov
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩ y hy
  exact ((P.analytic_transition Q y hy.1).contDiffAt.restrict_scalars ℝ).contDiffWithinAt

end PolarVolumes.Analytic.Section

#print axioms PolarVolumes.Analytic.Section.smooth_product
