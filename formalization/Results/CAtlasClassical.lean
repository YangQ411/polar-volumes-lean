import Results.CAtlasLimit
import Results.CAtlasControl
import Results.CAtlasBalls
noncomputable section
namespace PolarVolumes.Schauder
open Set Filter MeasureTheory Metric LocalLift LocalLift.Sobolev
open scoped Topology ContDiff
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 9000
variable {O : Set Z} {u : Z → ℝ} {B α : ℝ}

theorem smooth_limit {f : ℕ → Z → ℝ} (ho : IsOpen O)
    (ha : 0 < α) (hl : α < 1) (hb : 0 ≤ B)
    (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (h0 : ∀ n, BoundedLip O B (f n))
    (h1 : ∀ n, BoundedLip O B (fderiv ℝ (f n)))
    (h2 : ∀ n, BoundedLip O B (fderiv ℝ (fderiv ℝ (f n))))
    (ht : ∀ᵐ x ∂volume.restrict O, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    ∃ g, Jet O α (gapFactor α 1 * B) g ∧ g =ᵐ[volume.restrict O] u := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨g,hg,_,tg⟩ := lip_limit l h0
  obtain ⟨D,hD,t₁,tD⟩ := lip_limit (V:=Grad Z) l h1
  obtain ⟨H,hH,t₂,_⟩ := lip_limit (V:=Hess Z) l h2
  have hd (x) (hx : x ∈ O) : HasFDerivAt g (D x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn ho t₁
      (fun n y _ => ((hf n).differentiable (by simp) y).hasFDerivAt) tg hx
  have hh (x) (hx : x ∈ O) : HasFDerivAt (fderiv ℝ g) (H x) x := by
    have h : HasFDerivAt D (H x) x :=
      hasFDerivAt_of_tendstoLocallyUniformlyOn ho t₂
        (fun n y _ => (((hf n).fderiv_right (m:=∞) (by simp)).differentiable (by simp) y).hasFDerivAt) tD hx
    apply h.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx] with z hz using (hd z hz).fderiv
  have hC := pair_bound (U:=O) ha hb zero_lt_one H hH.1 (by
    intro x hx y hy hxy
    exact (hH.2 x hx y hy).trans (mul_le_mul_of_nonneg_left
      (Real.self_le_rpow_of_le_one dist_nonneg hxy.le hl.le) hb))
  have hle := le_mul_of_one_le_left hb (gap_ge zero_lt_one α)
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro x hx
    refine ⟨(hd x hx).differentiableAt,(hh x hx).differentiableAt,(hg.1 x hx).trans hle,?_⟩
    rw [(hh x hx).fderiv,(hd x hx).fderiv]
    exact ⟨(hD.1 x hx).trans hle,hC.1 _ hx⟩
  · intro x hx y hy
    rw [(hh x hx).fderiv,(hh y hy).fderiv]
    exact hC.2 x hx y hy
  filter_upwards [ht,ae_restrict_mem ho.measurableSet] with x hx hx'
  exact tendsto_nhds_unique (tg x hx') (hx.mono_left (Ultrafilter.of_le _))

#print axioms smooth_limit
end PolarVolumes.Schauder