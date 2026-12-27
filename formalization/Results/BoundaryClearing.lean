import Results.BoundaryOrder

noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Input Set Matrix MeasureTheory Filter
open scoped ContDiff MatrixOrder Topology
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] [Nonempty ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body) {B R : ℝ} {f g : Plane → ℝ}
    (U V : Barrier (body v z)) (hw : V.g = Reference.g v F z)
    (A : Primal (body v z) f U.q) (G : Primal (body v z) g V.q)
    (h : Gap.Trace.Estimate f g B R)
    {k : Plane → Plane} (dk : ∀ q ∈ body v z, ContDiffAt ℝ ∞ k q)
    (hu : U.g = Weight.grad v F z k)

include hv hz hw A G h dk hu in
theorem disc_interior_bounds (q : Plane) (hq : q ∈ interior (body v z)) :
    ((1/B)/(R*B))^2 * Weight.disc v F z (fun _ => 0) q ≤
      Weight.disc v F z (fderiv ℝ k) q ∧
    Weight.disc v F z (fderiv ℝ k) q ≤
      ((R*B)/(1/B))^2 * Weight.disc v F z (fun _ => 0) q := by
  have hp := Gap.Trace.factor_pos U V A G h
  have hc := Gap.Trace.same_moment v F z hv hz U V hw A G h q hq
  rw [← hw] at hc
  have lo := dual_det_order V U q hq (a := (1/B)/(R*B)) (b := 1)
    (div_pos (one_div_pos.mpr h.1) hp) (fun d => by simpa only [one_mul] using (hc d).1)
  have hi := dual_det_order U V q hq (a := 1) (b := (R*B)/(1/B))
    one_pos (fun d => by simpa only [one_mul] using (hc d).2)
  rw [hw,hu,Weight.hessian v F z k hv dk q hq,one_pow,one_mul] at lo hi
  have he : Weight.M v F z (fun _ => 0) q = fderiv ℝ (Reference.g v F z) q := by
    rw [Weight.M,add_zero]
  have ht : 0 ≤ 9 * ∏ l, Label.ℓ v z q l :=
    mul_nonneg (by norm_num) (Finset.prod_nonneg fun l _ => (Label.signs v F z hv hq l).le)
  rw [(Weight.spec v F z (fun _ => 0) hv q hq).2,
    (Weight.spec v F z (fderiv ℝ k) hv q hq).2,he]
  constructor
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left lo ht
  · rw [mul_left_comm (((R*B)/(1/B)) ^ 2)]
    exact mul_le_mul_of_nonneg_left hi ht

include hv hz hw A G h dk hu in
/-- No positivity of the corrected clearing polynomial is assumed. The
smooth correction and interior comparison suffice even at a vertex. -/
theorem disc_closed_bounds (q : Plane) (hq : q ∈ body v z) :
    ((1/B)/(R*B))^2 * Weight.disc v F z (fun _ => 0) q ≤
      Weight.disc v F z (fderiv ℝ k) q ∧
    Weight.disc v F z (fderiv ℝ k) q ≤
      ((R*B)/(1/B))^2 * Weight.disc v F z (fun _ => 0) q := by
  have hq' : q ∈ closure (interior (body v z)) := by
    rw [U.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,U.inside⟩]
    exact subset_closure hq
  have : (𝓝[interior (body v z)] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hq'
  have hJ : ContDiffAt ℝ ∞ (fun x => (3:ℝ) • fderiv ℝ k x) q :=
    (contDiffAt_const (c:=(3:ℝ))).smul ((dk q hq).fderiv_right (by simp))
  have e := (PolyCore.rec_smooth _ (Label.normal F z) (Label.ℓ v z) hJ
    (fun i => (PolyCore.smooth ⟨_,PolyCore.label_poly v z i⟩).contDiffAt)
    Finset.univ.toList).2.2
  change ContDiffAt ℝ ∞ (Weight.disc v F z (fderiv ℝ k)) q at e
  have c := (Weight.num_cont v F z (fun _ => 0) (fun _ _ => continuousAt_const) q hq).2
  have ed := e.continuousAt.tendsto.mono_left
    (show 𝓝[interior (body v z)] q ≤ 𝓝 q from nhdsWithin_le_nhds)
  have ec := c.tendsto.mono_left
    (show 𝓝[interior (body v z)] q ≤ 𝓝 q from nhdsWithin_le_nhds)
  constructor
  · apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul ec) ed
    filter_upwards [self_mem_nhdsWithin] with x hx using
      (disc_interior_bounds hv hz U V hw A G h dk hu x hx).1
  · apply le_of_tendsto_of_tendsto ed (tendsto_const_nhds.mul ec)
    filter_upwards [self_mem_nhdsWithin] with x hx using
      (disc_interior_bounds hv hz U V hw A G h dk hu x hx).2

include hv hz hw A G h dk hu in
theorem disc_from_comparison (hg : GoodCone.good v F.next)
    (q : Plane) (hq : q ∈ body v z) :
    0 < Weight.disc v F z (fderiv ℝ k) q := by
  have hp := div_pos (one_div_pos.mpr h.1) (Gap.Trace.factor_pos U V A G h)
  exact (mul_pos (pow_pos hp 2) (Weight.reference_pos v F z hv hz hg q hq)).trans_le
    (disc_closed_bounds hv hz U V hw A G h dk hu q hq).1

#print axioms disc_closed_bounds
#print axioms disc_from_comparison
end PolarVolumes.LocalLift
