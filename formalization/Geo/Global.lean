import OrbitDual
import Mathlib.Topology.Algebra.ConstMulAction

/-! Globalization on the normalized link. The charts use the *given*
torus action, on the *same* space, in the common real dual. -/
noncomputable section
open Set P2B Topology Filter
namespace Geo

variable {Y : Type*} [TopologicalSpace Y] [MulAction T Y]

/-- The precise local inputs. A chart here contains the full orbit of
each of its points, and no other points of the same fiber. -/
def AllCharts (M : Y → P6.Dual) : Prop :=
  ∀ x, ∃ U, x ∈ U ∧ TauCeti.IsConvexChart M U ∧
    ∀ y ∈ U, U ∩ M ⁻¹' {M y} = range (fun g : T => g • y)

variable {M : Y → P6.Dual}

abbrev toImage (f : Y → P6.Dual) (y : Y) : ↥(range f) := ⟨f y,y,rfl⟩

/-- The orbit equivalence relation is the original one. Its quotient has
the quotient topology. The range has the topology induced from the dual. -/
structure Global (M : Y → P6.Dual) : Prop where
  continuous : Continuous M
  proper : IsProperMap M
  compact : IsCompact (range M)
  convex : Convex ℝ (range M)
  connected : ∀ v ∈ range M, IsConnected (M ⁻¹' {v})
  fiber : ∀ x, M ⁻¹' {M x} = range (fun g : T => g • x)
  quotient : ∃ e : MulAction.orbitRel.Quotient T Y ≃ₜ ↥(range M),
    ∀ x, e (Quotient.mk (MulAction.orbitRel T Y) x) = toImage M x
  openMap : IsOpenMap (toImage M)

theorem Global.nhds (h : Global M) {x : Y} {U : Set Y} (hx : U ∈ 𝓝 x) :
    M '' U ∈ 𝓝[range M] (M x) := by
  have hm := h.openMap.image_mem_nhds hx
  have ht := mem_nhds_subtype_iff_nhdsWithin.mp hm
  rw [image_image] at ht
  exact ht

theorem Global.orbit_iff (h : Global M) {x y : Y} :
    M y = M x ↔ ∃ g : T, g • x = y := by
  change y ∈ M ⁻¹' {M x} ↔ _
  rw [h.fiber]
  rfl

variable [T2Space Y] [ContinuousSMul T Y]

/-- A full orbit is open relative to its global fiber by the local chart
law, and closed by compactness of the torus. -/
theorem AllCharts.singleOrbit (h : AllCharts M) (x : Y)
    (hc : IsPreconnected (M ⁻¹' {M x})) :
    M ⁻¹' {M x} = range (fun g : T => g • x) := by
  obtain ⟨U,hx,c,f⟩ := h x
  let O := range (fun g : T => g • x)
  have hO : IsClosed O :=
    (isCompact_range (continuous_id.smul (continuous_const (y := x)) :
      Continuous (fun g : T => g • x))).isClosed
  have eq : U ∩ M ⁻¹' {M x} = O := f x hx
  refine Subset.antisymm ?_ (by rw [← f x hx]; exact inter_subset_right)
  intro y hy
  by_contra hn
  have hcover : M ⁻¹' {M x} ⊆ U ∪ Oᶜ := fun z _ => by
    by_cases hz : z ∈ O
    · exact Or.inl (show z ∈ U ∩ M ⁻¹' {M x} from eq.symm ▸ hz).1
    · exact Or.inr hz
  obtain ⟨z,hz,hU,hnot⟩ := hc U Oᶜ c.isOpen hO.isOpen_compl hcover
    ⟨x,rfl,hx⟩ ⟨y,hy,hn⟩
  exact hnot (eq ▸ (show z ∈ U ∩ M ⁻¹' {M x} from ⟨hU,hz⟩))

variable [CompactSpace Y]

omit [T2Space Y] in

/-- The compact-to-Hausdorff argument identifies the quotient topology,
and the quotient projection of a group action is open. -/
theorem orbitSpace (hc : Continuous M)
    (hf : ∀ x, M ⁻¹' {M x} = range (fun g : T => g • x)) :
    ∃ e : MulAction.orbitRel.Quotient T Y ≃ₜ ↥(range M),
      (∀ x, e (Quotient.mk (MulAction.orbitRel T Y) x) = toImage M x) ∧
      IsOpenMap (toImage M) := by
  let R := MulAction.orbitRel T Y
  have hrel (x y : Y) : R x y ↔ M x = M y := by
    change x ∈ range (fun g : T => g • y) ↔ x ∈ M ⁻¹' {M y}
    rw [hf]
  let f : Quotient R → ↥(range M) :=
    Quotient.lift (toImage M) fun x y h => Subtype.ext ((hrel x y).mp h)
  have inj : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    exact Quotient.sound ((hrel a b).mpr (congrArg Subtype.val h))
  have surj : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    exact ⟨Quotient.mk R x,rfl⟩
  have hq : IsOpenQuotientMap (Quotient.mk R) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hcont : Continuous f := hq.isQuotientMap.continuous_iff.mpr (hc.subtype_mk fun x => ⟨x,rfl⟩)
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨inj,surj⟩) hcont
  exact ⟨e,fun _ => rfl,e.isOpenMap.comp hq.isOpenMap⟩

variable [ConnectedSpace Y]

theorem globalize (hc : Continuous M) (h : AllCharts M) : Global M := by
  have charts : ∀ x, ∃ U, x ∈ U ∧ TauCeti.IsConvexChart M U := by
    intro x
    obtain ⟨U,hx,c,_⟩ := h x
    exact ⟨U,hx,c⟩
  have hp := hc.isProperMap
  have pc := hp.isPreconnected_preimage_singleton_of_isConvexChart charts
  have fiber := fun x => h.singleOrbit x (pc (M x))
  obtain ⟨e,he,ho⟩ := orbitSpace hc fiber
  refine ⟨hc,hp,isCompact_range hc,hp.convex_range_of_isConvexChart charts,?_,
    fiber,⟨e,he⟩,ho⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x,rfl⟩, pc (M x)⟩

#check globalize
#print axioms globalize
#print axioms Global.nhds
#print axioms Global.orbit_iff
end Geo
