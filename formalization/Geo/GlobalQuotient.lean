import Geo.GlobalRead

/-! The positive cone quotient, without a properness assertion at zero. -/
open Set P2B P3A Filter Topology Module
noncomputable section
namespace Geo

variable {Y X : Type*} [TopologicalSpace Y] [MulAction T Y]
  [TopologicalSpace X] [MulAction T X]
  {M : Y → P6.Dual} {b : E 3} {μ : X → P6.Dual} {r : X → ℝ} {pr : X → Y}

/-- Recovering the radial coordinate and the normalized moment value
gives an explicit homeomorphism on the punctured image. -/
theorem Radial.imageProduct (a : Radial M μ r pr) (p : Global M)
    (level : ∀ y, M y b = 1/2) (hc : Continuous μ)
    (ho : IsOpenMap (fun x => ((⟨r x,a.pos x⟩ : Ioi (0:ℝ)),pr x))) :
    IsOpenMap (toImage μ) ∧
    ∃ e : ↥(range μ) ≃ₜ (↥(Ioi (0:ℝ)) × ↥(range M)),
      ∀ x, e (toImage μ x) = (⟨r x,a.pos x⟩, toImage M (pr x)) := by
  have eq (x : X) : 2 * μ x b = r x ^ 2 := by
    rw [a.hom,smul_apply,smul_eq_mul,level]; ring
  have pos (v : ↥(range μ)) : 0 < 2 * v.val b := by
    obtain ⟨_,x,rfl⟩ := v
    exact (eq x).symm ▸ sq_pos_of_pos (a.pos x)
  have norm (x : X) : normalizeAt b (μ x) = M (pr x) := by
    unfold normalizeAt
    rw [eq,a.hom,inv_smul_smul₀ (pow_ne_zero 2 (a.pos x).ne')]
  have mem (v : ↥(range μ)) : normalizeAt b v.val ∈ range M := by
    obtain ⟨_,x,rfl⟩ := v
    exact ⟨_,(norm x).symm⟩
  let f : ↥(range μ) → ↥(Ioi (0:ℝ)) × ↥(range M) := fun v =>
    (⟨Real.sqrt (2 * v.val b),Real.sqrt_pos.mpr (pos v)⟩, ⟨normalizeAt b v.val,mem v⟩)
  have form (x : X) : f (toImage μ x) = (⟨r x,a.pos x⟩, toImage M (pr x)) :=
    Prod.ext (Subtype.ext ((congrArg Real.sqrt (eq x)).trans (Real.sqrt_sq (a.pos x).le)))
      (Subtype.ext (norm x))
  have cont : Continuous f := by
    have hc' : Continuous (fun v : ↥(range μ) => 2 * v.val b) := by fun_prop
    exact (hc'.sqrt.subtype_mk _).prodMk
      (((hc'.inv₀ fun v => (pos v).ne').smul continuous_subtype_val).subtype_mk _)
  have inj : Function.Injective f := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ he
    change f (toImage μ x) = f (toImage μ y) at he
    rw [form,form] at he
    have hr : r x = r y := congrArg (fun v => v.1.val) he
    have hm : M (pr x) = M (pr y) := congrArg (fun v => v.2.val) he
    apply Subtype.ext
    change μ x = μ y
    rw [a.hom,a.hom,hr,hm]
  have surj : Function.Surjective f := by
    rintro ⟨⟨s,hs⟩,⟨_,y,rfl⟩⟩
    obtain ⟨x,rfl,rfl⟩ := a.onto s hs y
    exact ⟨_,form x⟩
  have op : IsOpenMap (f ∘ toImage μ) := by
    rw [show f ∘ toImage μ = Prod.map id (toImage M) ∘
      (fun x => ((⟨r x,a.pos x⟩ : Ioi (0:ℝ)),pr x)) from funext form]
    exact (IsOpenMap.id.prodMap p.openMap).comp ho
  have fc : Continuous (toImage μ) := hc.subtype_mk _
  have fs : Function.Surjective (toImage μ) := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  refine ⟨?_,(Equiv.ofBijective f ⟨inj,surj⟩).toHomeomorphOfContinuousOpen
    cont (IsOpenMap.of_comp fc fs op),form⟩
  intro U hU
  have hh := (op U hU).preimage cont
  rwa [image_comp,preimage_image_eq _ inj] at hh

variable [ContinuousSMul T X]

theorem Radial.quotient (a : Radial M μ r pr) (p : Global M)
    (level : ∀ y, M y b = 1/2) (hc : Continuous μ)
    (ho : IsOpenMap (fun x => ((⟨r x,a.pos x⟩ : Ioi (0:ℝ)),pr x))) :
    ∃ e : MulAction.orbitRel.Quotient T X ≃ₜ ↥(range μ),
      ∀ x, e (Quotient.mk (MulAction.orbitRel T X) x) = toImage μ x := by
  have op := (a.imageProduct p level hc ho).1
  have fiber := (p.cone b level μ r pr a.pos a.sep a.fixed a.compat a.hom).2.2.1
  let R := MulAction.orbitRel T X
  have hrel (x y : X) : R x y ↔ μ x = μ y := by
    change x ∈ range (fun g : T => g • y) ↔ x ∈ μ ⁻¹' {μ y}
    rw [fiber]
  let f : Quotient R → ↥(range μ) :=
    Quotient.lift (toImage μ) fun x y h => Subtype.ext ((hrel x y).mp h)
  have inj : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro x y h
    exact Quotient.sound ((hrel x y).mpr (congrArg Subtype.val h))
  have surj : Function.Surjective f := by
    rintro ⟨_,x,rfl⟩
    exact ⟨Quotient.mk R x,rfl⟩
  have hq : IsOpenQuotientMap (Quotient.mk R) := MulAction.isOpenQuotientMap_quotientMk
  have cont : Continuous f := hq.continuous_comp_iff.mp (hc.subtype_mk fun x => ⟨x,rfl⟩)
  have of' : IsOpenMap f := hq.isOpenMap_iff.mpr op
  exact ⟨(Equiv.ofBijective f ⟨inj,surj⟩).toHomeomorphOfContinuousOpen cont of', fun _ => rfl⟩

#check Radial.imageProduct
#print axioms Radial.imageProduct
#check Radial.quotient
#print axioms Radial.quotient
end Geo
