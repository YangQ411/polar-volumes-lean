import Results.HAtlasKoszul
noncomputable section
namespace PolarVolumes.Analytic.LinkIntegral.Intrinsic
open Area Transverse Set Filter Patch Levi Moment
open PentagonToric (Vec)
open Reduction.Patch (Coord U)
open scoped ContDiff Topology Real Matrix ComplexOrder Classical
open Levi.Kaehler

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 18000
variable {ι : Type} [Fintype ι] {v : ι → Vec} {z : Plane}
    {S : Solution (interior (body v z))}
    (c : ChartConclusion v z S)
    (cov : Covering v)
    (hp : ReebSlice.positive v (Comparison.direction z))
    (P Q R : Patch v)


theorem real_transition {t : W} (h : t ∈ P.overlap Q) :
    fderiv ℝ (P.transition Q) t = (fderiv ℂ (P.transition Q) t).restrictScalars ℝ :=
  (P.analytic_transition Q t h).differentiableAt.fderiv_restrictScalars ℝ

theorem transition_metric {t : W} (h : t ∈ P.overlap Q) (u v : W) :
    pull (c.choose ∘ Q.write) (P.transition Q) t u v =
    normalizedMetric (c.choose ∘ P.write) t u v := by
  rw [pull,real_transition P Q h]
  exact (P.normalized_overlap Q c.choose h ((smooth_potential c Q (P.in_target Q h)).of_le (by simp))
    ((smooth_potential c P h.1).of_le (by simp)) u v).2.symm

theorem transition_onto {t : W} (h : t ∈ P.overlap Q) :
    Function.Surjective (fderiv ℝ (P.transition Q) t) := by
  have p : P.write t ∈ P.source := P.chart.map_target h.1
  have q : P.write t ∈ Q.source := h.2
  intro w
  refine ⟨between Q P (P.write t) w,?_⟩
  have eq := (cocycle Q P Q q p q w).trans (self_basis Q q w)
  unfold between at eq
  rw [P.read_write _ h.1] at eq
  rw [real_transition P Q h]
  exact eq

theorem connection_change {t : W} (h : t ∈ P.overlap Q) (u v : W) :
    accelerate (c.choose ∘ Q.write) (P.transition Q) t u v =
    (fderiv ℝ (P.transition Q) t) (Christoffel (matrix (c.choose ∘ P.write)) t u v) := by
  let A := P.transition Q
  let f := c.choose ∘ P.write
  let g := c.choose ∘ Q.write
  let D := fderiv ℝ A t
  have d : ContDiffAt ℝ 2 A t := ((P.analytic_transition Q t h).contDiffAt (n:=2)).restrict_scalars ℝ
  have hf : ContDiffAt ℝ 4 f t := (smooth_potential c P h.1).of_le (by simp)
  have hg : ContDiffAt ℝ 4 g (A t) := (smooth_potential c Q (P.in_target Q h)).of_le (by simp)
  have pg := matrix_pos c Q (P.in_target Q h)
  have e (u v : W) : (fun s => pull g A s u v) =ᶠ[𝓝 t] fun s => normalizedMetric f s u v := by
    have ho : IsOpen (P.overlap Q) := (P.chart.symm.trans Q.chart).open_source
    filter_upwards [ho.eventually_mem h] with s hs using transition_metric c P Q hs u v
  let C := Christoffel (matrix f) t u v
  let B := accelerate g A t u v
  have hh (w : W) : normalizedMetric g (A t) B w = normalizedMetric g (A t) (D C) w := by
    obtain ⟨x,rfl⟩ := transition_onto P Q h w
    have hK := pull_koszul d hg pg u v x
    rw [(e v x).fderiv_eq,(e u x).fderiv_eq,(e u v).fderiv_eq,← koszul hf (matrix_pos c P h.1),
      ← transition_metric c P Q h C x] at hK
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hK
  change B = D C
  by_contra hn
  have hm := (normalized_positive (hg.of_le (by norm_num)) pg _ (sub_ne_zero.mpr hn)).1
  rw [map_sub (normalizedMetric g _),sub_apply,hh,sub_self] at hm
  exact lt_irrefl _ hm

#print axioms connection_change

end PolarVolumes.Analytic.LinkIntegral.Intrinsic
