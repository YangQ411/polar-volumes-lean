import Geo.Product

noncomputable section
open P2B P3 P3A Set Module Topology Filter
open scoped ContDiff Manifold

namespace Geo
open Extend
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4500
variable {Y E' A : Type*} [TopologicalSpace Y] [MulAction T Y] [TopologicalSpace A]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {m : Y → P6.Dual} {y : Y}


namespace Product
variable (p q : Product I m y)
def sectionMap (p : Product I m y) (v : P6.Dual) := p.inverse (1,v)
theorem section_smooth : ContMDiffOn 𝓘(ℝ,P6.Dual) I ∞ p.sectionMap p.O :=
  p.ext.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun _ hx => ⟨mem_univ _,hx⟩)
theorem section_at (v : P6.Dual) (h : v ∈ p.O) (hv : v ∈ range m) :
    p.phase (p.sectionMap v) = 1 ∧ m (p.sectionMap v) = v := p.right 1 v h hv

variable {z : Y} (q' : Product I m z)
def transition (p : Product I m y) (q' : Product I m z) (v : P6.Dual) :=
  q'.phase (p.sectionMap v)
theorem transition_smooth :
    ContMDiffOn 𝓘(ℝ,P6.Dual) torModel ∞ (p.transition q') (p.O ∩ q'.O ∩ range m) := by
  apply q'.smooth.comp (p.section_smooth.mono (inter_subset_left.trans inter_subset_left))
  rintro v ⟨⟨hp,hq⟩,hv⟩
  change m (p.sectionMap v) ∈ q'.O
  rwa [(p.section_at v hp hv).2]

variable (inv : ∀ g : T, ∀ x, m (g • x) = m x)
include inv in
theorem reconstruction (x) (hx : m x ∈ p.O) :
    S0.symm (p.phase x,1) • p.sectionMap (m x) = x := by
  let g := S0.symm (p.phase x,1)
  have hm := p.section_at (m x) hx (mem_range_self x)
  have he : m (g • p.sectionMap (m x)) = m x := (inv _ _).trans hm.2
  have hu := p.left (g • p.sectionMap (m x)) (by rwa [he])
  rw [he,p.action _ _ (show m (p.sectionMap (m x)) ∈ p.O by rw [hm.2];exact hx),
    hm.1,mul_one] at hu
  unfold g at hu
  rw [S0.apply_symm_apply] at hu
  exact hu.symm.trans (p.left x hx)

include inv in
theorem change (x) (hx : m x ∈ p.O) (hz : m x ∈ q'.O) :
    q'.phase x = p.phase x * p.transition q' (m x) := by
  have h := q'.action (S0.symm (p.phase x,1)) (p.sectionMap (m x))
    (by rw [(p.section_at (m x) hx (mem_range_self x)).2];exact hz)
  rw [p.reconstruction inv x hx,S0.apply_symm_apply] at h
  exact h

include inv in
theorem cocycle {w : Y} (q'' : Product I m w) (v)
    (hx : v ∈ p.O) (hz : v ∈ q'.O) (hw : v ∈ q''.O) (hv : v ∈ range m) :
    p.transition q'' v = p.transition q' v * q'.transition q'' v := by
  have hi := (p.section_at v hx hv).2
  have hh := q'.change q'' inv (p.sectionMap v) (by rwa [hi]) (by rwa [hi])
  rw [hi] at hh
  exact hh
end Product
end Geo
#print axioms Geo.Product.change
#print axioms Geo.Product.cocycle
