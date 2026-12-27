import Geo.Global
import Mathlib.Analysis.Convex.Extrema

/-! Transport of link charts and the local-to-global step for actual
supporting inequalities. No ambient openness of a chart is used. -/
open Set P2B P3A Filter Topology
noncomputable section
namespace Geo

variable {Y X : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace X]
  {M : Y → P6.Dual}

/-- Pull back a chart on a presentation of the link. The action on the
presentation is allowed to be an explicit map, as in the pilot's output. -/
theorem conjugate (e : Y ≃ₜ X) {act : T → X → X} {N : X → P6.Dual}
    (compat : ∀ g y, e (g • y) = act g (e y)) (moment : ∀ y, M y = N (e y))
    {U : Set X} (c : TauCeti.IsConvexChart N U)
    (orbit : ∀ x ∈ U, U ∩ N ⁻¹' {N x} = range (fun g => act g x)) :
    TauCeti.IsConvexChart M (e ⁻¹' U) ∧
    ∀ y ∈ e ⁻¹' U, (e ⁻¹' U) ∩ M ⁻¹' {M y} = range (fun g : T => g • y) := by
  have im (W : Set Y) : M '' W = N '' (e '' W) := by
    rw [image_image]
    exact congrArg (fun f => f '' W) (funext moment)
  have eq : M '' (e ⁻¹' U) = N '' U := by
    rw [im,image_preimage_eq U e.surjective]
  refine ⟨⟨c.isOpen.preimage e.continuous,eq.symm ▸ c.convex_image,?_,?_⟩,?_⟩
  · intro W hW ho y hy
    rw [eq,im,moment]
    exact c.image_mem_nhdsWithin _ (image_subset_iff.mpr hW) (e.isOpenMap W ho)
      _ (mem_image_of_mem _ hy)
  · intro v
    have he : e.symm '' (U ∩ N ⁻¹' {v}) = (e ⁻¹' U) ∩ M ⁻¹' {v} := by
      ext y
      rw [e.image_symm]
      simp only [mem_preimage,mem_inter_iff,moment]
    rw [← he]
    exact (c.isPreconnected_inter_preimage_singleton v).image _ e.symm.continuous.continuousOn
  · intro y hy
    ext z
    change (e z ∈ U ∧ M z = M y) ↔ ∃ g : T, g • y = z
    rw [moment,moment]
    change e z ∈ U ∩ N ⁻¹' {N (e y)} ↔ _
    rw [orbit _ hy]
    simp only [mem_range,← compat,e.injective.eq_iff]

/-- Exact germ equality, not merely inclusion of a chart image. -/
theorem Global.germ (h : Global M) {x : Y} {U : Set Y} (hx : U ∈ 𝓝 x) :
    M '' U =ᶠ[𝓝 (M x)] range M := by
  apply nhdsWithin_eq_iff_eventuallyEqSet.mp
  exact le_antisymm (nhdsWithin_mono _ (image_subset_range _ _))
    (nhdsWithin_le_of_mem (h.nhds hx))

/-- With invariant charts the inverse image of the entire chart image
contains no additional sheet. -/
theorem Global.saturated (h : Global M) {U : Set Y}
    (f : ∀ x ∈ U, U ∩ M ⁻¹' {M x} = range (fun g : T => g • x)) :
    M ⁻¹' (M '' U) = U := by
  refine Subset.antisymm ?_ (subset_preimage_image _ _)
  rintro y ⟨x,hx,he⟩
  have hy : y ∈ M ⁻¹' {M x} := he.symm
  rw [h.fiber,← f x hx] at hy
  exact hy.1

/-- An active inward inequality in any link chart is valid on the whole
normalized image. The direction u need not be integral. -/
theorem Global.support (h : Global M) {x : Y} {U : Set Y} (hx : U ∈ 𝓝 x)
    {u : E 3} (active : M x u = 0) (side : ∀ y ∈ U, 0 ≤ M y u) :
    ∀ v ∈ range M, 0 ≤ v u := by
  let f : P6.Dual →ₗ[ℝ] ℝ := {
    toFun v := v u
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hmin : IsLocalMinOn f (range M) (M x) := by
    filter_upwards [h.nhds hx] with v hv
    obtain ⟨y,hy,rfl⟩ := hv
    exact active.le.trans (side y hy)
  have hg := IsMinOn.of_isLocalMinOn_of_convexOn (mem_range_self x) hmin
    (f.convexOn h.convex)
  exact fun _ hv => active.ge.trans (hg hv)

#check conjugate
#print axioms conjugate
#check Global.germ
#print axioms Global.germ
#check Global.saturated
#print axioms Global.saturated
#check Global.support
#print axioms Global.support
end Geo
