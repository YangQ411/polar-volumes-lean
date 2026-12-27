import Results.FCompactMain
noncomputable section
namespace PolarVolumes.LocalLift.PathCompact
open Set Filter MeasureTheory Metric Schauder Sobolev Sobolev.Dirichlet
open scoped Topology ContDiff Matrix MatrixOrder 
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 360000


/-- A countable set of scalar samples selects one subsequence. Every possible
ultralimit of that subsequence is determined by the same dense samples. -/
theorem sample_diagonal {E : Type} [TopologicalSpace E] [SecondCountableTopology E]
    {S : Set E} {f : ℕ → E → ℝ} {c : ℕ → ℝ}
    (h : ∀ l : Ultrafilter ℕ, ∃ g : E → ℝ, ContinuousOn g S ∧
      ∀ x ∈ S, Tendsto (fun n => f n x) (l : Filter ℕ) (𝓝 (g x)))
    (hc : ∃ r : ℝ, Tendsto c ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) (𝓝 r)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (r : ℝ) (g : E → ℝ), Tendsto (c ∘ σ) atTop (𝓝 r) ∧
      ContinuousOn g S ∧ ∀ x ∈ S, Tendsto (fun n => f (σ n) x) atTop (𝓝 (g x)) := by
  classical
  obtain ⟨D,hD,hi,hd⟩ := TopologicalSpace.exists_countable_dense_subset S
  letI : Countable D := hD.to_subtype
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨g,hg,ht⟩ := h l
  obtain ⟨r,hr⟩ := hc
  let u := fun n => (c n,fun x : D => f n x)
  let a := (r,fun x : D => g x)
  have ha : Tendsto u (l : Filter ℕ) (𝓝 a) :=
    hr.prodMk_nhds (tendsto_pi_nhds.mpr fun x => ht x (hi x.property))
  obtain ⟨σ,hσ,hs⟩ := (ha.mapClusterPt.mono (Ultrafilter.of_le _)).tendsto_subseq
  refine ⟨σ,hσ,r,g,(continuous_fst.tendsto a).comp hs,hg,?_⟩
  intro x hx
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro L hL
  obtain ⟨b,hb,hb'⟩ := h (L.map σ)
  have hu (y) (hy : y ∈ S) : Tendsto (fun n => f (σ n) y) (L : Filter ℕ) (𝓝 (b y)) := by
    have hh := hb' y hy
    rw [Ultrafilter.coe_map,tendsto_map'_iff] at hh
    exact hh
  have he : EqOn g b D := by
    intro y hy
    have h₀ : Tendsto (fun n => f (σ n) y) atTop (𝓝 (g y)) :=
      ((continuous_apply (⟨y,hy⟩ : D)).tendsto a.2).comp ((continuous_snd.tendsto a).comp hs)
    exact tendsto_nhds_unique (h₀.mono_left hL) (hu _ (hi hy))
  rw [he.of_subset_closure hg hb hi hd hx]
  exact hu x hx

theorem jets_of_values {f : ℕ → Z4 → ℝ} {g : Z4 → ℝ} {U : Set Z4}
    (ho : IsOpen U)
    (h : ∀ x ∈ U, ∃ W ∈ 𝓝 x, ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      (∀ z ∈ W, ContDiffAt ℝ ∞ (f n) z ∧ ‖f n z‖ ≤ B) ∧ BoundedLip W B (fullTrace (f n)))
    (ht : ∀ x ∈ U, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ∀ x ∈ U, Tendsto (fun n => chartEntries (f n) x) atTop (𝓝 (chartEntries g x)) := by
  intro x hx
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro l hl
  let v := fun y => limUnder (l : Filter ℕ) (fun n => f n y)
  have he : g =ᶠ[𝓝 x] v := by
    filter_upwards [ho.mem_nhds hx] with z hz using ((ht z hz).mono_left hl).limUnder_eq.symm
  have he' : chartEntries g x = chartEntries v x := by
    unfold chartEntries
    rw [he.eq_of_nhds,(he.fderiv (𝕜:=ℝ)).fderiv_eq,he.fderiv_eq (𝕜:=ℝ)]
  rw [he']
  exact (compact_limit l h x hx).2.1

#print axioms sample_diagonal
#print axioms jets_of_values
end PolarVolumes.LocalLift.PathCompact
