import Results.RealizeEnergy
import Results.RealizeApprox
noncomputable section
namespace PolarVolumes.LocalLift
open Area Set Filter MeasureTheory WithLp Linearization Linearization.Model Transverse Input
open PentagonToric (Vec)
open scoped Topology RealInnerProductSpace
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

variable {K : Set Plane} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [CompleteSpace B] (W : Plane → Differential →L[ℝ] B) (hw : Continuous W)

theorem UniformFirst.graph {f : Plane → ℝ} {D : Plane → Differential}
    (hk : IsCompact K) (hf : ContinuousOn f K) (hd : ContinuousOn D K)
    (ha : UniformFirst K f D) :
    ∃ x : space hk W hw, ⇑(J hk W hw x) =ᵐ[volume.restrict K] f ∧
      ⇑x.val.snd =ᵐ[volume.restrict K] (fun q => W q (D q)) ∧
      ∃ g : ℕ → tests, Tendsto (fun n => test (A hk) (derivL W hk hw) (g n)) atTop (𝓝 x) ∧
        ∀ n, ∀ q ∈ K, dist ((g n).val q) (f q) ≤ 1 / ((n:ℝ)+1) := by
  obtain ⟨v,hv⟩ := l2_represent hk hf
  obtain ⟨w,hw'⟩ := l2_represent hk (hw.continuousOn.clm_apply hd)
  let e := fun n : ℕ => 1 / ((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g hg using fun n : ℕ => ha (e n) (by unfold e; positivity)
  have hv' : Tendsto (fun n => A hk (g n)) atTop (𝓝 v) := by
    apply l2_of_uniform hk he
    intro n
    filter_upwards [ae_restrict_mem hk.measurableSet,hv,
      realize_ae hk tests.subtype (fun a => (tests_smooth a).continuous) (g n)] with q hq h₁ h₂
    change (A hk (g n)) q = (g n).val q at h₂
    rw [h₁,h₂,← dist_eq_norm]
    exact (hg n q hq).1
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (f:=W) hw.continuousOn
  have ht : Tendsto (fun n => C * e n) atTop (𝓝 0) := by simpa using he.const_mul C
  have hwd : Tendsto (fun n => derivL W hk hw (g n)) atTop (𝓝 w) := by
    apply l2_of_uniform hk ht
    intro n
    filter_upwards [ae_restrict_mem hk.measurableSet,hw',
      realize_ae hk (differential W) (smooth_differential W hw) (g n)] with q hq h₁ h₂
    change (derivL W hk hw (g n)) q = W q (fderiv ℝ (g n).val q) at h₂
    rw [h₁,h₂,← map_sub]
    refine ((W q).le_opNorm _).trans (mul_le_mul (hC q hq) ?_
      (norm_nonneg _) ((norm_nonneg (W q)).trans (hC q hq)))
    rw [← dist_eq_norm]
    exact (hg n q hq).2
  let p := toLp 2 (v,w)
  have hg' : Tendsto (fun n => Model.graph (A hk) (derivL W hk hw) (g n)) atTop (𝓝 p) :=
    ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hv'.prodMk_nhds hwd)
  have hp : p ∈ graphSpace (A hk) (derivL W hk hw) :=
    mem_closure_of_tendsto hg' (Eventually.of_forall fun n => ⟨g n,rfl⟩)
  exact ⟨⟨p,hp⟩,hv,hw',g,tendsto_subtype_rng.mpr hg',fun n q hq => (hg n q hq).1⟩

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {C : Lifted.Cover I Z4 Plane} {α : ℝ}
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)

include hv in
theorem Genuine.energy_graph (H : Genuine v z C) (T : Target (body v z))
    (u : C.TwoSpace α) (ha : 0 < α) :
    ∃ x : space T.compact W hw, ⇑(J T.compact W hw x) =ᵐ[volume.restrict (body v z)] jetValue u ∧
      ⇑x.val.snd =ᵐ[volume.restrict (body v z)] (fun q => W q (interiorD (body v z) (jetValue u) q)) ∧
      ∃ g : ℕ → tests, Tendsto (fun n => test (A T.compact) (derivL W T.compact hw) (g n))
        atTop (𝓝 x) ∧ ∀ n, ∀ q ∈ body v z, dist ((g n).val q) (jetValue u q) ≤ 1 / ((n:ℝ)+1) :=
  UniformFirst.graph W hw T.compact (H.descent ha (C.inclusion α u))
    (H.derivative_extension hv T u ha).1 (H.smooth_tests hv T u ha)

#print axioms Genuine.energy_graph
end PolarVolumes.LocalLift