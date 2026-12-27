import Extremal.TraceLocal
noncomputable section
namespace Extremal
open Geo Geo.Transport Geo.Forward P2Q PolarVolumes PolarVolumes.Analytic LinkIntegral Fwd.Warp
open MeasureTheory Set TopologicalSpace Filter P3A
open PolarVolumes.Reduction.Patch (Coord)
open scoped ContDiff Real Topology Classical Manifold
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 90000
set_option synthInstance.maxHeartbeats 700000
set_option maxRecDepth 3000
variable {M J : Type} [TopologicalSpace M] [MeasurableSpace M] [ChartedSpace Coord M]
  {D : J → OpenPartialHomeomorph M Coord} {g : J → P2Q.Field}
  {ν : Measure M} {a : C(Reduction.T,C(M,M))} {b : ConeHessian.Space}
  {ξ : J → Domain → Domain} {η : J → P2Q.Form} {k : ℕ}
  (h : Link k D g ξ η a b ν) (d : RealData D g ξ a)


variable {i j : J} {p : R}

include h in
theorem shift_zero (i j : J) (hp : 0 < p.1) :
    shift D a i j 0 p = (A D j) ((A D i).symm p) := by
  change (p.1,Vol.chart D j (a 0 ((Vol.chart D i).symm p.2))) =
    (Real.exp (Real.log p.1),Vol.chart D j ((Vol.chart D i).symm p.2))
  rw [Real.exp_log hp,h.torus.2.2.1]

include h d in
theorem change_data (hp : p ∈ (A D i).target) (hy : (A D i).symm p ∈ (A D j).source) :
    Transition d i j 0 p := by
  apply transition h d i j 0 p hp.1
  rw [h.torus.2.2.1,← Vol.source]
  exact hy.2

theorem change_negJ (hp : p ∈ (A D i).target) (hy : (A D i).symm p ∈ (A D j).source)
    (u : E 3) : fderiv ℝ (shift D a i j 0) p (negJ h d i u p) =
      negJ h d j u (shift D a i j 0 p) := by
  let _ := h.coneAction
  let L := ContinuousLinearEquiv.refl ℝ R
  let _ := h.charts L
  let q := h.canonical d L
  have he : shift D a i j 0 =ᶠ[𝓝 p] (A D j) ∘ (A D i).symm := by
    filter_upwards [(A D i).open_target.mem_nhds hp] with z hz
    exact shift_zero h i j hz.1
  have h₁ := (q.w i).sendD (q.w j) (p:=(A D i).symm p) ((A D i).map_target hp) hy q.joint u
  change fderiv ℝ ((A D j) ∘ (A D i).symm) ((A D i) ((A D i).symm p))
    ((q.w i).speed ((A D i) ((A D i).symm p)) u) =
    (q.w j).speed (((A D j) ∘ (A D i).symm) p) u at h₁
  rw [(A D i).right_inv hp,← he.fderiv_eq,← he.self_of_nhds] at h₁
  have h₂ := (change_data h d hp hy).tensor.complex ((q.w i).speed p u)
  change fderiv ℝ (shift D a i j 0) p (-((q.P i).J p ((q.w i).speed p u))) = _
  rw [map_neg]
  change -(fderiv ℝ (shift D a i j 0) p ((coneTensor (g i) (d.J i)).J p ((q.w i).speed p u))) = _
  rw [← h₂,h₁]
  rfl

theorem div_overlap {t : ℝ × M} (hi : t ∈ (A D i).source) (hj : t ∈ (A D j).source) (u : E 3) :
    div (d.conn i) (negJ h d i u) (A D i t) =
    div (d.conn j) (negJ h d j u) (A D j t) := by
  have hp := (A D i).map_source hi
  have hy : (A D i).symm ((A D i) t) ∈ (A D j).source := by rwa [(A D i).left_inv hi]
  have ht := change_data h d hp hy
  have he : shift D a i j 0 (A D i t) = A D j t := by
    rw [shift_zero h i j hp.1,(A D i).left_inv hi]
  rw [← he]
  have hz : shift D a i j 0 (A D i t) ∈ (A D j).target := he.symm ▸ (A D j).map_source hj
  refine div_transfer ht.smooth ht.invertible ((negJ_smooth h d (i:=i) hp u).differentiableAt (by simp))
    ((negJ_smooth h d (i:=j) hz u).differentiableAt (by simp)) ht.connection ?_
  filter_upwards [(A D i).open_target.mem_nhds hp,
    ((A D i).symm.continuousAt hp) ((A D j).open_source.mem_nhds hy)] with z h₁ h₂
  exact change_negJ h d h₁ h₂ u

theorem div_global (hf : ∀ i p, p ∈ region (Vol.chart D i).target → RicciFlat (d.conn i) p)
    (hp : p ∈ region (Vol.chart D i).target) {z : R} (hz : z ∈ region (Vol.chart D j).target)
    (u : E 3) : div (d.conn i) (negJ h d i u) p = div (d.conn j) (negJ h d j u) z := by
  let _ := h.connected
  let f : M → ℝ := fun y => div (d.conn (h.idx y)) (negJ h d (h.idx y) u) (A D (h.idx y) (0,y))
  have H (l : J) {x : R} (hx : x ∈ region (Vol.chart D l).target) (y : M) (hy : y ∈ (D l).source) :
      f y = div (d.conn l) (negJ h d l u) x := by
    have h₁ : ((0:ℝ),y) ∈ (A D l).source := ⟨trivial,by simpa using hy⟩
    exact (div_overlap h d (h.idx_cone (0,y)) h₁ u).trans (div_local h d hf ((A D l).map_source h₁) hx u)
  have hc : IsLocallyConstant f := by
    apply ((IsLocallyConstant.tfae f).out 1 2).mpr
    intro y
    filter_upwards [(D (h.idx y)).open_source.mem_nhds (h.idx_mem y)] with y' h'
    exact H (h.idx y) ((A D (h.idx y)).map_source (h.idx_cone (0,y))) y' h'
  let y := (Vol.chart D i).symm p.2
  let y' := (Vol.chart D j).symm z.2
  have hy : y ∈ (D i).source := by rw [← Vol.source]; exact (Vol.chart D i).map_target hp.2
  have hy' : y' ∈ (D j).source := by rw [← Vol.source]; exact (Vol.chart D j).map_target hz.2
  exact (H i hp y hy).symm.trans ((hc.apply_eq_of_preconnectedSpace y y').trans (H j hz y' hy'))


theorem height_trace (hf : ∀ i p, p ∈ region (Vol.chart D i).target → RicciFlat (d.conn i) p) :
    ∃ L : P6.Dual, L b = 3 ∧ ∀ i p, p ∈ region (Vol.chart D i).target →
      ∀ u : E 3, div (d.conn i) (negJ h d i u) p = 2 * L u := by
  obtain ⟨y⟩ := h.inhabited
  let i := h.idx y
  let p := A D i (0,y)
  have hp : p ∈ region (Vol.chart D i).target := (A D i).map_source (h.idx_cone (0,y))
  have sm (u : E 3) := (negJ_smooth h d hp u).differentiableAt (by simp)
  have ad (u v : E 3) : negJ h d i (u+v) = negJ h d i u + negJ h d i v := by
    funext x
    simp only [negJ,negField,map_add,Pi.add_apply,neg_add]
  have sc (t : ℝ) (u : E 3) : negJ h d i (t • u) = t • negJ h d i u := by
    funext x
    simp only [negJ,negField,map_smul,Pi.smul_apply,smul_neg]
  refine ⟨weightAt (d.conn i) (negJ h d i) p sm ad sc,?_,?_⟩
  · change div (d.conn i) (negJ h d i b) p / 2 = 3
    rw [div_reeb h d hp]
    norm_num
  · intro j z hz u
    change _ = 2 * (div (d.conn i) (negJ h d i u) p / 2)
    rw [div_global h d hf hz hp]
    ring

end Extremal
