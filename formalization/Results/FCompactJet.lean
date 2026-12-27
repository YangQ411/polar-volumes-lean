import Results.FCompactControl
noncomputable section
namespace PolarVolumes.LocalLift.PathCompact
open Set Filter MeasureTheory Metric Schauder Sobolev Sobolev.Dirichlet
open scoped Topology ContDiff Matrix MatrixOrder 
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 360000

variable {O : Set Z4} {B α : ℝ} {f : ℕ → Z4 → ℝ}

/-- Simultaneous value, gradient and Hessian convergence on a convex chart.
The limit inherits the original Hölder bound. -/
theorem jet_limit (l : Ultrafilter ℕ) (ha : 0 < α)
    (ho : IsOpen O) (hc : Convex ℝ O) (h : ∀ n, Jet O α B (f n)) :
    ∃ g, Jet O α B g ∧ ContDiffOn ℝ 2 g O ∧
      ∀ x ∈ O, Tendsto (fun n => chartEntries (f n) x) (l : Filter ℕ) (𝓝 (chartEntries g x)) := by
  have h₀ (n : ℕ) : BoundedLip O B (f n) := by
    refine ⟨fun x hx => ?_,fun x hx y hy => ?_⟩
    · rw [Real.norm_eq_abs]; exact ((h n).1 x hx).2.2.1
    rw [dist_eq_norm]
    exact hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((h n).1 z hz).1) (fun z hz => ((h n).1 z hz).2.2.2.1) hy hx
  have h₁ (n : ℕ) : BoundedLip O B (fderiv ℝ (f n)) := by
    refine ⟨fun x hx => ((h n).1 x hx).2.2.2.1,fun x hx y hy => ?_⟩
    rw [dist_eq_norm]
    exact hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((h n).1 z hz).2.1) (fun z hz => ((h n).1 z hz).2.2.2.2) hy hx
  have h₂ (n : ℕ) : Control O α B (fderiv ℝ (fderiv ℝ (f n))) :=
    ⟨fun x hx => ((h n).1 x hx).2.2.2.2,(h n).2⟩
  obtain ⟨g,hg,_,tg⟩ := lip_limit l h₀
  obtain ⟨D,hD,t₁,tD⟩ := lip_limit (V:=Grad Z4) l h₁
  obtain ⟨H,hH,t₂,tH⟩ := control_limit (V:=Hess Z4) l ha h₂
  have hd (x) (hx : x ∈ O) : HasFDerivAt g (D x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn ho t₁
      (fun n y hy => ((h n).1 y hy).1.hasFDerivAt) tg hx
  have hh (x) (hx : x ∈ O) : HasFDerivAt (fderiv ℝ g) (H x) x := by
    have ht : HasFDerivAt D (H x) x :=
      hasFDerivAt_of_tendstoLocallyUniformlyOn ho t₂
        (fun n y hy => ((h n).1 y hy).2.1.hasFDerivAt) tD hx
    apply ht.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx] with z hz using (hd z hz).fderiv
  refine ⟨g,⟨?_,?_⟩,?_,?_⟩
  · intro x hx
    refine ⟨(hd x hx).differentiableAt,(hh x hx).differentiableAt,?_,?_⟩
    · simpa using hg.1 x hx
    rw [(hh x hx).fderiv,(hd x hx).fderiv]
    exact ⟨hD.1 x hx,hH.1 x hx⟩
  · intro x hx y hy
    rw [(hh x hx).fderiv,(hh y hy).fderiv]
    exact hH.2 _ hx _ hy
  · apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=1) ho).2
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply (contDiffOn_succ_iff_fderiv_of_isOpen (n:=0) ho).2
    refine ⟨fun x hx => (hh x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    rw [contDiffOn_zero]
    exact (control_cont ha hH).congr (fun z hz => (hh z hz).fderiv)
  intro x hx
  unfold chartEntries
  rw [(hh x hx).fderiv,(hd x hx).fderiv]
  exact (tg x hx).prodMk_nhds ((tD x hx).prodMk_nhds (tH x hx))

#print axioms jet_limit
end PolarVolumes.LocalLift.PathCompact
