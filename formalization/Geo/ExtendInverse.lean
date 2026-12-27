import Geo.ExtendMomentIFT

noncomputable section
open P3 P3A P2B Set Filter Topology Module
open scoped Manifold ContDiff
namespace Geo.Extend
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000

variable {X V D : Type*} [TopologicalSpace X] [MulAction T X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {S H Y A : Type*} [TopologicalSpace S] [Group S] [Group H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace A]
  [ChartedSpace A S] {I : ModelWithCorners ℝ Y A}

abbrev Change (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] :=
  PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,D) D D ∞

def lift (I : ModelWithCorners ℝ Y A) (S : Type*) [TopologicalSpace S] [ChartedSpace A S]
    (e : Change D) : PartialDiffeomorph (I.prod 𝓘(ℝ,D)) (I.prod 𝓘(ℝ,D)) (S × D) (S × D) ∞ where
  toPartialEquiv := (PartialEquiv.refl S).prod e.toPartialEquiv
  open_source := isOpen_univ.prod e.open_source
  open_target := isOpen_univ.prod e.open_target
  contMDiffOn_toFun := contMDiff_fst.contMDiffOn.prodMk
    (e.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hx => hx.2))
  contMDiffOn_invFun := contMDiff_fst.contMDiffOn.prodMk
    (e.symm.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hx => hx.2))

theorem inverseBall {f : D → D} (hf : IsLocalDiffeomorphAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ f 0)
    (rot : H → D → D) (hrot : ∀ h z, dist (rot h z) 0 = dist z 0)
    {R : ℝ} (hR : 0 < R) (eq : ∀ h z, z ∈ Metric.ball 0 R → f (rot h z) = rot h (f z)) :
    ∃ (e : Change D) (ρ : ℝ), 0 < ρ ∧ e (f 0) = 0 ∧
      Metric.ball (f 0) ρ ⊆ e.source ∧
      MapsTo e (Metric.ball (f 0) ρ) (Metric.ball 0 R) ∧
      (∀ z ∈ Metric.ball (f 0) ρ, f (e z) = z) ∧
      ∀ h z, z ∈ Metric.ball (f 0) ρ → e (rot h z) = rot h (e z) := by
  obtain ⟨p,hp,he⟩ := hf
  have h0 : f 0 = p 0 := he hp
  have ht : f 0 ∈ p.target := h0.symm ▸ p.map_source hp
  have hh : p.symm (f 0) = 0 := by rw [h0]; exact p.left_inv hp
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (p.open_source.mem_nhds hp) (Metric.ball_mem_nhds 0 hR))
  have small : p.symm ⁻¹' Metric.ball 0 δ ∈ 𝓝 (f 0) := by
    have hct : ContinuousAt p.symm (f 0) := p.toOpenPartialHomeomorph.continuousAt_symm ht
    apply hct.preimage_mem_nhds
    rw [hh]
    exact Metric.ball_mem_nhds _ hδ
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (p.open_target.mem_nhds ht) small)
  have id (z) (hz : z ∈ Metric.ball (f 0) ρ) : f (p.symm z) = z :=
    (he (p.map_target (hsub hz).1)).trans (p.right_inv (hsub hz).1)
  refine ⟨p.symm,ρ,hρ,hh,fun _ hz => (hsub hz).1,
    fun _ hz => (hu (hsub hz).2).2,id,?_⟩
  intro h z hz
  have hr : rot h (p.symm z) ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,hrot]
    exact Metric.mem_ball.mp (hsub hz).2
  have eq' : p (rot h (p.symm z)) = rot h z := by
    rw [← he (hu hr).1,eq h _ (hu (hsub hz).2).2,id z hz]
  rw [← eq']
  exact p.left_inv (hu hr).1

theorem normalizedTube [CompactSpace S] [T2Space X]
    [TopologicalSpace.PseudoMetrizableSpace S] [TopologicalSpace.PseudoMetrizableSpace X]
    [ContMDiffMul I ∞ S]
    (s : T ≃* S × H) (σ : D → X) (rot : H → D → D)
    (f : D → D) (hf : IsLocalDiffeomorphAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ f 0)
    (hrot : ∀ h z, dist (rot h z) 0 = dist z 0)
    (hrot' : ∀ h z, dist (rot h z) (f 0) = dist z (f 0))
    {R : ℝ} (hR : 0 < R) (eq : ∀ h z, z ∈ Metric.ball 0 R → f (rot h z) = rot h (f z))
    (heq : ∀ h z, z ∈ Metric.ball 0 R → σ (rot h z) = s.symm (1,h) • σ z)
    (hstab : ∀ g : T, g • σ 0 = σ 0 → (s g).1 = 1)
    (hs : ∀ g : T, ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (fun x : X => g • x))
    (hbase : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ,D)) 𝓘(ℝ,V) ∞ (P4.extend s σ) (1,0)) :
    ∃ (τ : D → X) (r : ℝ) (Φ : PartialDiffeomorph (I.prod 𝓘(ℝ,D)) 𝓘(ℝ,V) (S × D) X ∞),
      τ (f 0) = σ 0 ∧ P4.IsTube s τ rot (f 0) r Φ ∧
      ∀ x ∈ Φ.source, ∃ z ∈ Metric.ball 0 R, f z = x.2 ∧ Φ x = s.symm (x.1,1) • σ z := by
  obtain ⟨e,ρ,hρ,he,hsub,hm,hf',hr⟩ := inverseBall hf rot hrot hR eq
  have hmem : ((1:S),f 0) ∈ (lift I S e).source :=
    ⟨mem_univ _,hsub (Metric.mem_ball_self hρ)⟩
  have hh : lift I S e (1,f 0) = (1,0) := Prod.ext rfl he
  have local' : IsLocalDiffeomorphAt (I.prod 𝓘(ℝ,D)) 𝓘(ℝ,V) ∞
      (P4.extend s (σ ∘ e)) (1,f 0) :=
    IsLocalDiffeomorphAt.comp _ _ ((lift I S e).isLocalDiffeomorphAt _ _ _ hmem)
      (show IsLocalDiffeomorphAt (I.prod 𝓘(ℝ,D)) 𝓘(ℝ,V) ∞ (P4.extend s σ)
        (lift I S e (1,f 0)) by rwa [hh])
  have heq' (h z) (hz : z ∈ Metric.ball (f 0) ρ) :
      (σ ∘ e) (rot h z) = s.symm (1,h) • (σ ∘ e) z := by
    rw [Function.comp_apply,hr h z hz,heq h _ (hm hz),Function.comp_apply]
  have h0 : (σ ∘ e) (f 0) = σ 0 := congrArg σ he
  obtain ⟨r,h,Φ,hΦ⟩ := P4.tube (I:=I) s (σ ∘ e) hρ rot hrot' heq'
    (fun g hg => hstab g (by rwa [h0] at hg)) hs local'
  refine ⟨_,r,Φ,h0,hΦ,?_⟩
  intro x hx
  rw [hΦ.source] at hx
  have hv := Metric.ball_subset_ball h hx.2
  exact ⟨_,hm hv,hf' _ hv,by rw [hΦ.forward]; rfl⟩

end Geo.Extend
#print axioms Geo.Extend.inverseBall
#print axioms Geo.Extend.normalizedTube
