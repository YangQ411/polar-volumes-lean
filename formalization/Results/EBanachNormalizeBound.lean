import Results.EBanachNormalizeJet
noncomputable section
namespace PolarVolumes.LocalLift
open Area Set Filter Lifted
open scoped Topology ContDiff
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 320000
namespace ChartNorm
variable {J : Type} {A : Cover J Z4 Plane} {α : ℝ} (u : A.TwoSpace α) (i : J)

theorem entries_site {x : Z4} (hx : x ∈ A.U i) :
    chartEntries (jetValue u ∘ A.proj i) x =
      (u.val.1.val.val.1 ⟨i,x,hx⟩,u.val.2.1.val.1 ⟨i,x,hx⟩,u.val.2.2.val.1 ⟨i,x,hx⟩) := by
  have h : jetValue u ∘ A.proj i =ᶠ[𝓝 x] fun z => u.val.1.val.val.1 (A.coord i z) := by
    filter_upwards [(A.op i).mem_nhds hx] with z hz
    rw [A.coord_in _ _ hz]
    exact descend_site (A.inclusion α u) ⟨i,z,hz⟩
  have h₁ : fderiv ℝ (jetValue u ∘ A.proj i) =ᶠ[𝓝 x] fun z => u.val.2.1.val.1 (A.coord i z) := by
    filter_upwards [(A.op i).mem_nhds hx,h.eventuallyEq_nhds] with z hz he
    exact he.fderiv_eq.trans (u.property i z hz).1.fderiv
  have h₂ := h₁.fderiv_eq (𝕜:=ℝ)
  rw [chartEntries,h.eq_of_nhds,h₁.eq_of_nhds,h₂,(u.property i x hx).2.fderiv,A.coord_in i x hx]

theorem chart_bound {x y : Z4} (hx : x ∈ A.U i) (hy : y ∈ A.U i) :
    ‖chartEntries (jetValue u ∘ A.proj i) x - chartEntries (jetValue u ∘ A.proj i) y‖ ≤
      max ‖u.val.1.val‖ (max ‖u.val.2.1‖ ‖u.val.2.2‖) * dist x y ^ α := by
  rw [entries_site u i hx,entries_site u i hy]
  let a : A.Site := ⟨i,x,hx⟩
  let b : A.Site := ⟨i,y,hy⟩
  have h0 : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg _
  exact max_le ((A.holder u.val.1.val a b rfl).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) h0))
    (max_le ((A.holder u.val.2.1 a b rfl).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) h0))
      ((A.holder u.val.2.2 a b rfl).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) h0)))

#print axioms chart_bound
end ChartNorm
end PolarVolumes.LocalLift
