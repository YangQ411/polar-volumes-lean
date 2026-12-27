import Results.InteriorGraph
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Mat4} {u θ χ η : Z → ℝ}

lemma simultaneous_limit {ι : Type} (I : Finset ι)
    {s : ι → ℕ → Scalar V} {H : ι → Scalar V}
    (h : ∀ i, Tendsto (s i) atTop (𝓝 (H i))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ z ∂volume.restrict V, ∀ i ∈ I, Tendsto (fun n => s i (σ n) z) atTop (𝓝 (H i z)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨id,strictMono_id,Eventually.of_forall fun z i hi => by simp at hi⟩
  | @insert i I _ ih =>
    obtain ⟨σ,hσ,hs⟩ := ih
    obtain ⟨τ,hτ,ht⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((h i).comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨σ ∘ τ,hσ.comp hτ,?_⟩
    filter_upwards [hs,ht] with z hz hw
    intro j hj
    rcases Finset.mem_insert.mp hj with he|he
    · subst j
      exact hw
    exact (hz j he).comp hτ.tendsto_atTop

def secondOp (C : Z → Mat4) (z : Z) (g : Vec4) (H : Mat4) :=
    ∑ i, ((∑ j, C z i j * H j i) + (dCoeff C i z *ᵥ g) i)

theorem smooth_secondOp (hu : ContDiff ℝ ∞ u) (hC : SmoothCoeff V C)
    {z : Z} (hz : z ∈ V) :
    divergence C u z = secondOp C z (realGrad u z)
      (Matrix.of fun j i => part i (part j u) z) := by
  unfold divergence secondOp
  apply Finset.sum_congr rfl
  intro i _
  rw [show realGrad (flux C u i) z i = part i (flux C u i) z from rfl,
    part_flux hC hu i i hz]
  congr 1
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.of_apply,part_commute hu i j]
  rfl

lemma secondOp_cont (C : Z → Mat4) (z : Z) :
    Continuous (fun d : Vec4 × Mat4 => secondOp C z d.1 d.2) := by
  unfold secondOp
  fun_prop

set_option maxHeartbeats 1400000 in
theorem strong_equation (hC : SmoothCoeff V C) (ho : IsOpen V)
    {u : ℕ → Z → ℝ} {d : Idx → ℕ → Scalar V} {r : ℕ → Scalar V}
    {g : Idx → Scalar V} {G : Scalar V}
    (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hr : ∀ n, ⇑(r n) =ᵐ[volume.restrict V] divergence C (u n)) (hr' : Tendsto r atTop (𝓝 G))
    (hd : ∀ i n, ⇑(d i n) =ᵐ[volume.restrict V] part i (u n))
    (hd' : ∀ i, Tendsto (d i) atTop (𝓝 (g i)))
    {H : Idx → Idx → Scalar V} {s : Idx → Idx → ℕ → Scalar V}
    (hs : ∀ i j n, ⇑(s i j n) =ᵐ[volume.restrict V]
      (fun z => η z * part j (part i (u n)) z))
    (hs' : ∀ i j, Tendsto (s i j) atTop (𝓝 (H i j))) :
    ∀ᵐ z ∂volume.restrict V, η z = 1 →
      G z = secondOp C z (fun i => g i z) (Matrix.of fun i j => H i j z) := by
  obtain ⟨σ,hσ,hSeq⟩ := simultaneous_limit Finset.univ hd'
  obtain ⟨τ,hτ,hT⟩ := simultaneous_limit (Finset.univ : Finset (Idx × Idx))
    (s:=fun p => s p.1 p.2 ∘ σ) (H:=fun p => H p.1 p.2)
    (fun p => (hs' p.1 p.2).comp hσ.tendsto_atTop)
  obtain ⟨ρ,hρ,hR⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hr'.comp (hσ.comp hτ).tendsto_atTop)).exists_seq_tendsto_ae
  have dd : ∀ᵐ z ∂volume.restrict V, ∀ i n, d i n z = part i (u n) z :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hd i)
  have rr : ∀ᵐ z ∂volume.restrict V, ∀ n, r n z = divergence C (u n) z :=
    ae_all_iff.mpr hr
  have ss : ∀ᵐ z ∂volume.restrict V, ∀ i j n, s i j n z = η z * part j (part i (u n)) z :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (hs i j)
  filter_upwards [ae_restrict_mem ho.measurableSet,hSeq,hT,hR,dd,rr,ss] with z hz hg hh hG he hf hj
  intro h1
  let p := σ ∘ τ ∘ ρ
  have ht : Tendsto (fun n => realGrad (u (p n)) z) atTop (𝓝 (fun i => g i z)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((hg i (Finset.mem_univ _)).comp (hτ.comp hρ).tendsto_atTop).congr'
      (Eventually.of_forall fun n => he i (p n))
  have hl : Tendsto (fun n => Matrix.of fun j i => part i (part j (u (p n))) z)
      atTop (𝓝 (Matrix.of fun i j => H i j z)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    apply ((hh (i,j) (Finset.mem_univ _)).comp hρ.tendsto_atTop).congr'
    refine Eventually.of_forall fun n => ?_
    change s i j (p n) z = part j (part i (u (p n))) z
    rw [hj,h1,one_mul]
  apply tendsto_nhds_unique hG
  refine (((secondOp_cont C z).tendsto _).comp (ht.prodMk_nhds hl)).congr'
    (Eventually.of_forall fun n => ?_)
  exact (smooth_secondOp (hu (p n)) hC hz).symm.trans (hf (p n)).symm

#print axioms simultaneous_limit
#print axioms strong_equation
end PolarVolumes.LocalLift.Sobolev
