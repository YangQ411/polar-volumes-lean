import Results.CornerFrame
import Results.MomentNecessity

noncomputable section
namespace PolarVolumes.Transverse.Label
open Area GoodCone Set Filter Topology
open PentagonToric (Vec)
open scoped ContDiff
variable {ι : Type} [Fintype ι] {v : ι → Vec} {F : Fan ι} {z : Plane}

omit [Fintype ι] in
lemma recurrence_cont {y : Plane} (J : Plane → End2) (a : ι → Plane)
    (c : Plane → ι → ℝ) (h : ContinuousAt J y) (hc : ∀ i, ContinuousAt (fun x => c x i) y)
    (l : List ι) : ContinuousAt (fun x => (expand (J x) a (c x) l).den) y ∧
      ContinuousAt (fun x => (expand (J x) a (c x) l).num) y ∧
      ContinuousAt (fun x => (expand (J x) a (c x) l).disc) y := by
  induction l with
  | nil => exact ⟨continuousAt_const,h,ContinuousLinearMap.continuous_det.continuousAt.comp h⟩
  | cons i l ih =>
    have mix (A : Plane → End2) (B : End2) (ha : ContinuousAt A y) :
        ContinuousAt (fun x => crossDet (A x) B) y := by
      have hu (i j : Fin 2) : ContinuousAt (fun x => A x (Pi.single i 1) j) y :=
        (continuous_apply j).continuousAt.comp (ha.clm_apply continuousAt_const)
      exact (((((hu 0 0).mul continuousAt_const).add ((hu 1 1).mul continuousAt_const)).sub
        ((hu 1 0).mul continuousAt_const)).sub ((hu 0 1).mul continuousAt_const))
    exact ⟨(hc i).mul ih.1, ((hc i).smul ih.2.1).add (ih.1.smul continuousAt_const),
      ((hc i).mul ih.2.2).add (mix _ _ ih.2.1)⟩

theorem regular_iff (hh : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
    {h : Plane → ℝ} {k : Plane → Plane}
    (dh : ∀ y ∈ body v z, ContinuousAt h y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y) :
    Regular v F z h k ↔ ∀ y ∈ interior (body v z),
      (fderiv ℝ (G v F z k) y).det =
        Real.exp (dot (G v F z k y) y - (entropy v z y + h y)) := by
  have cl (i) : Continuous (fun x => ℓ v z x i) := by
    simp_rw [affine v F z hh]
    unfold dot
    fun_prop
  constructor
  · intro eq y hy
    have a := eq y (interior_subset hy)
    rw [cleared _ _ _ (fun i => (signs v F z hh hy i).ne'),exp_identity v F z hh h k hy] at a
    rw [dg v F z hh hy (dk _ (interior_subset hy))]
    exact mul_left_cancel₀ (Finset.prod_pos (fun i _ => signs v F z hh hy i)).ne' a
  intro eq y hy
  have hm : y ∈ closure (interior (body v z)) := by
    rw [(convex F v hh z).closure_interior_eq_closure_of_nonempty_interior
      ⟨0, zero_interior F v hh z⟩]
    exact subset_closure hy
  let L := 𝓝[interior (body v z)] y
  have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hm
  have a := (recurrence_cont (fderiv ℝ k) (normal F z) (ℓ v z)
    ((dk y hy).continuousAt_fderiv (by simp)) (fun i => (cl i).continuousAt) Finset.univ.toList).2.2
  have r : ContinuousAt (rhs v z h k) y := by
    have hd' : Continuous (fun x => ∑ i, (ℓ v z x i - 1)) :=
      continuous_finsetSum _ (fun i _ => (cl i).sub continuous_const)
    have d (i : Fin 2) : ContinuousAt (fun x => k x i * x i) y :=
      ((continuous_apply i).continuousAt.comp (dk y hy).continuousAt).mul (continuous_apply i).continuousAt
    exact ((((d 0).add (d 1)).sub (dh y hy)).add hd'.continuousAt).rexp
  apply tendsto_nhds_unique (a.tendsto.mono_left (show L ≤ 𝓝 y from nhdsWithin_le_nhds))
  refine (r.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [show ∀ᶠ x in L, x ∈ interior (body v z) from self_mem_nhdsWithin] with x hx
  rw [rhs,cleared _ _ _ (fun i => (signs v F z hh hx i).ne'),exp_identity v F z hh h k hx,
    ← dg v F z hh hx (dk _ (interior_subset hx)),eq x hx]

/-- Analytic data still needed in each example. The local smoothness is in
ambient open neighborhoods and carries the gradient identity across faces. -/
structure Data (v : ι → Vec) (F : Fan ι) (z : Plane) where
  h : Plane → ℝ
  k : Plane → Plane
  smooth : ∀ y ∈ body v z, ∀ᶠ x in 𝓝 y, ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ k x ∧
    HasFDerivAt h (cot (k x)) x
  equation : ∀ y ∈ interior (body v z), (fderiv ℝ (G v F z k) y).det =
    Real.exp (dot (G v F z k y) y - (entropy v z y + h y))

variable [Nonempty ι]
def Data.asDual (d : Data v F z) (hz : z ∈ interior F.body)
    (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
    (height : ∀ i, (v i).2.2 = 1) : Dual (body v z) :=
  toDual v F height hv z hz (correct v F height hv z hz d.h (G v F z d.k)
    (fun y hy => (d.smooth y hy).self_of_nhds.2.2.differentiableAt)
    (fun y hy => differentiate v F z hv hy (d.smooth y (interior_subset hy)).self_of_nhds.2.2)
    (fun y hy => smooth_G v F z hv hy (d.smooth y (interior_subset hy)).self_of_nhds.2.1)
    d.equation)

def Data.primal (d : Data v F z) (hz : z ∈ interior F.body)
    (hv : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
    (height : ∀ i, (v i).2.2 = 1) : Solution (interior (body v z)) :=
  solve v F z hv height hz d.h d.k (fun y hy => (d.smooth y hy).self_of_nhds.2.2)
    (fun y hy => (d.smooth y hy).self_of_nhds.2.1)
    ((regular_iff hv (fun y hy => (d.smooth y hy).self_of_nhds.1.continuousAt)
      (fun y hy => (d.smooth y hy).self_of_nhds.2.1)).mpr d.equation)

theorem pentagon (d : Data PentagonToric.ray PentagonGeometry.fan z)
    (hz : z ∈ interior PentagonGeometry.fan.body) :
    Nonempty (Solution (interior (body PentagonToric.ray z))) ∧
    Comparison.Statement PentagonGeometry.fan z 3 11 univ ∧
    ReebSlice.Minimizes PentagonToric.ray (Comparison.direction z) := by
  let s := d.primal hz GoodCone.Pentagon.dual_eq PentagonToric.height_one
  exact ⟨⟨s⟩,solution_P z hz s⟩

theorem hexagon (d : Data HexagonToric.ray HexagonFan.fan z)
    (hz : z ∈ interior HexagonFan.fan.body) :
    Nonempty (Solution (interior (body HexagonToric.ray z))) ∧
    ∃ t ∈ Ioo (0:ℝ) 1, HexagonExact.poly t = 0 ∧ z = ![1,3*t] ∧
      Comparison.Statement HexagonFan.fan z 2 3 Flow.diagonal ∧
      ReebSlice.Minimizes HexagonToric.ray ![3,9*t,3] := by
  let s := d.primal hz GoodCone.Hexagon.dual_eq HexagonToric.height_one
  exact ⟨⟨s⟩,solution_H z hz s⟩

#print axioms regular_iff
#print axioms pentagon
#print axioms hexagon
end PolarVolumes.Transverse.Label
