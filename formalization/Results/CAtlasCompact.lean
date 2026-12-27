import Results.CAtlasControl
import Results.RealizeJet
noncomputable section
namespace PolarVolumes.Schauder
open Set Filter MeasureTheory Metric
open scoped Topology
set_option maxHeartbeats 700000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E} {α M N : ℝ}

theorem Jet.local_eq {u v : E → ℝ} (h : Jet V α M v) (hi : U ⊆ V) (ho : IsOpen V)
    (he : EqOn u v V) (hm : M ≤ N) : Jet U α N u := by
  have hv (x) (hx : x ∈ U) : u =ᶠ[𝓝 x] v := by
    filter_upwards [ho.mem_nhds (hi hx)] with y hy using he hy
  have hd (x) (hx : x ∈ U) := (hv x hx).fderiv (𝕜:=ℝ)
  constructor
  · intro x hx
    obtain ⟨ha,hb,hc,hd',he'⟩ := h.1 _ (hi hx)
    refine ⟨ha.congr_of_eventuallyEq (hv x hx),hb.congr_of_eventuallyEq (hd x hx),?_⟩
    rw [he (hi hx),(hd x hx).eq_of_nhds,(hd x hx).fderiv_eq]
    exact ⟨hc.trans hm,hd'.trans hm,he'.trans hm⟩
  intro x hx y hy
  rw [(hd x hx).fderiv_eq,(hd y hy).fderiv_eq]
  exact (h.2 x (hi hx) y (hi hy)).trans (mul_le_mul_of_nonneg_right hm (by positivity))

open PolarVolumes.LocalLift
variable {I : Type} [Finite I] {S : I → Set Z4} {u : I → Z4 → ℝ}
  {m : Z4 → ℝ}

theorem glue_open (ho : ∀ i, IsOpen (S i)) (hc : ∀ i, ContinuousOn (u i) (S i))
    (he : ∀ i, u i =ᵐ[volume.restrict (S i)] m) :
    ∃ f : Z4 → ℝ, (∀ i, EqOn f (u i) (S i)) ∧ f =ᵐ[volume.restrict (⋃ i, S i)] m := by
  classical
  have eq (i j : I) : EqOn (u i) (u j) (S i ∩ S j) := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ ((ho i).inter (ho j))
      ((hc i).mono inter_subset_left) ((hc j).mono inter_subset_right)
    filter_upwards [ae_mono (Measure.restrict_mono inter_subset_left le_rfl) (he i),
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (he j)] with x hx hy using hx.trans hy.symm
  let f := fun x => if h : ∃ i, x ∈ S i then u h.choose x else 0
  have ef (i) : EqOn f (u i) (S i) := by
    intro x hx
    have h : ∃ i, x ∈ S i := ⟨i,hx⟩
    rw [show f x = u h.choose x from dite_eq_left h]
    exact eq _ _ ⟨h.choose_spec,hx⟩
  refine ⟨f,ef,(ae_restrict_iUnion_iff S _).mpr ?_⟩
  intro i
  filter_upwards [he i,ae_restrict_mem (ho i).measurableSet] with x hx hx' using (ef i hx').trans hx

/-- Select finitely many domains and one radius before taking any solution data. -/
theorem compact_estimate {P : Type} {K : Set Z4} (hk : IsCompact K)
    (mass : P → Z4 → ℝ) (R : P → ℝ) (hr : ∀ p, 0 ≤ R p) (α : ℝ)
    (h : ∀ x ∈ K, ∃ W : Set Z4, IsOpen W ∧ x ∈ W ∧ ∃ C : ℝ, ∀ p,
       ∃ f : Z4 → ℝ, Jet W α (C * R p) f ∧ f =ᵐ[volume.restrict W] mass p) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p, ∃ f : Z4 → ℝ,
       (∀ x ∈ K, Jet (ball x δ) α (C * R p) f) ∧ f =ᵐ[volume.restrict K] mass p := by
  classical
  choose W ho hw c hp using (fun x : K => h x x.property)
  have hc : K ⊆ ⋃ x, W x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hw _⟩
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover W ho hc
  let V := fun i : t => W i.val
  have hv : K ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hmem,hm⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hmem⟩,hm⟩
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric hk (c:=V) (fun i => ho i.val) hv
  obtain ⟨C,hC⟩ := (finite_range (fun i : t => c i.val)).bddAbove
  refine ⟨δ,max 1 C,hδ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro p
  choose u hu he using fun i : t => hp i.val p
  have hcont (i : t) : ContinuousOn (u i) (V i) :=
    fun x hx => ((hu i).1 x hx).1.continuousAt.continuousWithinAt
  obtain ⟨f,hf,ha⟩ := glue_open (S:=V) (fun i => ho i.val) hcont he
  refine ⟨f,?_,ae_mono (Measure.restrict_mono hv le_rfl) ha⟩
  intro x hx
  obtain ⟨i,hi⟩ := hd x hx
  exact (hu i).local_eq hi (ho i.val) (hf i) (mul_le_mul_of_nonneg_right
    ((hC (mem_range_self i)).trans (le_max_right 1 C)) (hr p))

#print axioms compact_estimate
end PolarVolumes.Schauder