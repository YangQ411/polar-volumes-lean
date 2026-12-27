import Results.LiftBounds
noncomputable section
namespace PolarVolumes.LocalLift
open Filter Metric Set Matrix
open scoped Topology
set_option maxHeartbeats 420000

theorem small_posDef {n X J : Type} [Fintype n] [DecidableEq n] [TopologicalSpace X]
    [NormedAddCommGroup J] {K : Set X} (hk : IsCompact K)
    (B : X × J → Matrix n n ℝ)
    (hb : ∀ x ∈ K, (B (x,0)).PosDef) (hc : ∀ x ∈ K, ContinuousAt B (x,0))
    (hs : ∀ x ∈ K, ∀ j, (B (x,j)).IsHermitian) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ j, ‖j‖ < δ → (B (x,j)).PosDef := by
  let U := K ×ˢ sphere (0 : n → ℝ) 1
  let f := fun z : (X × (n → ℝ)) × J => z.1.2 ⬝ᵥ B (z.1.1,z.2) *ᵥ z.1.2
  have hp : U ×ˢ ({0} : Set J) ⊆ interior {z | 0 < f z} := by
    rintro ⟨⟨x,v⟩,j⟩ ⟨⟨hx,hv⟩,hj⟩
    change j = 0 at hj
    subst j
    have hv' : v ≠ 0 := by
      change v ∈ sphere (0 : n → ℝ) 1 at hv
      intro e
      simp [e] at hv
    have h0 : 0 < f ((x,v),0) := by simpa [f] using (hb x hx).dotProduct_mulVec_pos hv'
    have hc' : ContinuousAt f ((x,v),0) := by
      have h : Continuous (fun p : Matrix n n ℝ × (n → ℝ) => p.2 ⬝ᵥ (p.1 *ᵥ p.2)) :=
        continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
      have hg : ContinuousAt (fun z : (X × (n → ℝ)) × J => B (z.1.1,z.2)) ((x,v),0) :=
        ContinuousAt.comp (f:=fun z : (X × (n → ℝ)) × J => (z.1.1,z.2)) (x:=((x,v),0))
          (hc x hx) (continuous_fst.fst.prodMk continuous_snd).continuousAt
      exact ContinuousAt.comp (f:=fun z : (X × (n → ℝ)) × J => (B (z.1.1,z.2),z.1.2))
        (x:=((x,v),0)) h.continuousAt (hg.prodMk continuous_fst.snd.continuousAt)
    exact mem_interior_iff_mem_nhds.mpr (hc'.eventually (lt_mem_nhds h0))
  obtain ⟨u,v,_,ho,hu,hv,h⟩ := generalized_tube_lemma
    (hk.prod (isCompact_sphere _ _)) isCompact_singleton isOpen_interior hp
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hv (mem_singleton (0:J))))
  refine ⟨δ,hδ,fun x hx j hj => Matrix.PosDef.of_dotProduct_mulVec_pos (hs x hx j) ?_⟩
  intro w hw
  have hn := norm_ne_zero_iff.mpr hw
  have hw' : ‖w‖⁻¹ • w ∈ sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]
  have ht : 0 < f ((x, ‖w‖⁻¹ • w),j) :=
    interior_subset (h ⟨hu ⟨hx,hw'⟩,hd (by simpa [Metric.mem_ball] using hj)⟩)
  have ha : 0 < quotient (B (x,j)) (‖w‖⁻¹ • w) :=
    div_pos ht (dot_positive (smul_ne_zero (inv_ne_zero hn) hw))
  rw [quotient_smul _ _ (inv_ne_zero hn),quotient] at ha
  simpa using (div_pos_iff_of_pos_right (dot_positive hw)).mp ha

#print axioms small_posDef
end PolarVolumes.LocalLift
