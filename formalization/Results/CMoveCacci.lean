import Results.CMoveCut
import Results.CMoveRestrict
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev.Dirichlet
open MeasureTheory Set Filter
open scoped Topology ContDiff Matrix RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 7000
variable {V : Set Z} {χ : Z → ℝ}

variable {W U : Set Z} {C : Z → Block} {M a s : ℝ}

lemma bound_cutoff (ht : Test V χ) : ∃ D : ℝ, (∀ z, |χ z| ≤ D) ∧
    ∀ z i, |realGrad χ z i| ≤ D := by
  obtain ⟨D,hD⟩ := ht.compact.exists_bound_of_continuous ht.smooth.continuous
  choose E hE using fun i => (ht.partial i).compact.exists_bound_of_continuous
    (ht.partial i).smooth.continuous
  obtain ⟨B,hB⟩ := (finite_range E).bddAbove
  exact ⟨max D B,fun z => (hD z).trans (le_max_left _ _),fun z i =>
    (hE i z).trans ((hB (mem_range_self i)).trans (le_max_right _ _))⟩

lemma energy_interior (ho : IsOpen V) (hw : IsOpen W) (hi : W ⊆ V)
    (hc : SmoothCoeff V C) (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M)
    (hel : ∀ z ∈ V, ∀ v : Idx → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (ha : 0 < a) (ht : Test V χ) (h1 : ∀ z ∈ W, χ z = 1)
    {D : ℝ} (hq : ∀ z, |χ z| ≤ D) (hd : ∀ z i, |realGrad χ z i| ≤ D)
    {u : Ambient V} (hu : Approximable u) (he : WeakEnergy C s u) :
    (a^2/2) * (∑ i : Idx, ‖smaller hi u (some i)‖^2) ≤
      cost a M D s * ‖u none‖^2 := by
  obtain ⟨v,hv,hg⟩ := square_test ho ht hu
  obtain ⟨ht0,ht1⟩ := int_energy ho hc hM s u v.val
  let L := fun z => ∑ i : Idx, (u (some i) z)^2
  have hl : Integrable L (volume.restrict V) :=
    integrable_finsetSum Finset.univ (fun i _ => (Lp.memLp (u (some i))).integrable_sq)
  have hs (i : Idx) : Integrable (fun z => (u (some i) z)^2) (volume.restrict W) :=
    (Lp.memLp (u (some i))).integrable_sq.mono_measure (Measure.restrict_mono hi le_rfl)
  have hl' := (hl.indicator hw.measurableSet).const_mul (a^2/2)
  have hm := (Lp.memLp (u none)).integrable_sq.const_mul (cost a M D s)
  have hb : ∀ᵐ z ∂volume.restrict V, (a^2/2) * W.indicator L z ≤
      a * energy C s u v.val z + cost a M D s * (u none z)^2 := by
    filter_upwards [hv,hg,ae_restrict_mem ho.measurableSet] with z hvz hgz hz
    have hle : W.indicator L z ≤ χ z ^ 2 * ∑ i, gradSlot u z i ^ 2 := by
      by_cases hin : z ∈ W
      · simp [hin,h1 z hin,L,gradSlot]
      rw [indicator_of_notMem hin]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    rw [energy,hgz,hvz]
    exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ a^2/2)).trans
      (energy_le ha s (χ z) (u none z) (hq z) _ _ (hd z) (C z) (hM z hz) (hel z hz _))
  have hh := integral_mono_ae hl' ((ht0.const_mul a).add hm) hb
  simp only [Pi.add_apply] at hh
  rw [integral_add (ht0.const_mul a) hm,integral_const_mul,integral_const_mul,
    integral_const_mul,← ht1,he v,mul_zero,zero_add,integral_indicator hw.measurableSet,
    Measure.restrict_restrict hw.measurableSet,inter_eq_left.mpr hi] at hh
  unfold L at hh
  rw [integral_finsetSum _ (fun i _ => hs i)] at hh
  simp_rw [fun i => norm_sq _ (smaller_ae hi u (some i)),norm_sq (u none) EventuallyEq.rfl]
  exact hh

theorem caccioppoli (ho : IsOpen V) (hw : IsOpen W) (hk : IsCompact (closure W))
    (hi : closure W ⊆ V) (hc : SmoothCoeff V C) (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M)
    (hel : ∀ z ∈ V, ∀ v : Idx → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (ha : 0 < a) (s : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Ambient V, Approximable u → WeakEnergy C s u →
      ‖smaller (subset_closure.trans hi) u‖ ≤ B * ‖u none‖ := by
  obtain ⟨ζ,ht,h1⟩ := interior_cutoff ho hk hi
  obtain ⟨D,hq,hd⟩ := bound_cutoff ht
  let j : W ⊆ V := subset_closure.trans hi
  let L := 1 + cost a M D s / (a^2/2)
  have hL : 0 ≤ L := by unfold L cost; positivity
  refine ⟨Real.sqrt L,Real.sqrt_nonneg _,?_⟩
  intro u hu he
  have hb := energy_interior ho hw j hc hM hel ha ht h1 hq hd hu he
  have hm : ‖smaller j u none‖^2 ≤ ‖u none‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (restrictScalar_le j (u none)) 2
  have hg : (∑ i : Idx, ‖smaller j u (some i)‖^2) ≤
      cost a M D s / (a^2/2) * ‖u none‖^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < a^2/2),mul_comm]
    exact hb
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hL,PiLp.norm_sq_eq_of_L2 _ (smaller j u),Fintype.sum_option]
  unfold L
  rw [add_mul,one_mul]
  exact add_le_add hm hg

#print axioms caccioppoli

theorem interior_seven (ho : IsOpen V) (hw : IsOpen W) (hk : IsCompact (closure W))
    (hi : closure W ⊆ V) (hb : ∀ x ∈ W, |first x| ≤ 1)
    (hc : SmoothCoeff V C) (hM : ∀ z ∈ V, ∀ i j, |C z i j| ≤ M)
    (hel : ∀ z ∈ V, ∀ v : Idx → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (C z *ᵥ v))
    (hs : 4*|s| < a) (ht : Test W χ) (hu : U ⊆ W) (h1 : ∀ z ∈ U, χ z = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : Ambient V, Approximable u → WeakEnergy C s u →
      ∃ w : Ambient W, (⇑(w none) =ᵐ[volume.restrict W] ⇑(u none)) ∧ ‖w‖ ≤ B * ‖u none‖ ∧
        ∀ l : List Idx, l.length ≤ 7 → ∃ v : Scalar W,
          Spatial U (w none) l v ∧ ‖v‖ ≤ B * ‖u none‖ := by
  have ha : 0 < a := lt_of_le_of_lt (by positivity) hs
  have j : W ⊆ V := subset_closure.trans hi
  obtain ⟨A,hA,hA'⟩ := caccioppoli ho hw hk hi hc hM hel ha s
  obtain ⟨B,hB,hB'⟩ := identified_spatial (C:=C) (M:=M) hw hb
    (fun z hz => hc z (j hz)) (fun z hz => hM z (j hz))
    (fun z hz => hel z (j hz)) hs ht hu h1
  refine ⟨max A (B*A),hA.trans (le_max_left _ _),?_⟩
  intro u hx he
  have hle := hA' u hx he
  refine ⟨smaller j u,smaller_ae j u none,hle.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),?_⟩
  intro l hl
  obtain ⟨v,hv,hv'⟩ := hB' (smaller j u) (hx.shrink j) (he.shrink ho hw j hc hM) l hl
  refine ⟨v,hv,hv'.trans ((mul_le_mul_of_nonneg_left hle hB).trans ?_)⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

#print axioms interior_seven

end PolarVolumes.LocalLift.Sobolev.Dirichlet
