import Extremal.TopLift
import Geo.SingularOverlap

noncomputable section
namespace Extremal
open Set Topology Filter Geo P3A P2B
open scoped Manifold ContDiff
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 2600
variable {Y : Type} [TopologicalSpace Y] [MulAction T Y]
  {m : Y → P6.Dual} {b : E 3} {W : Finset (Z 3)}
variable {E' A : Type} [TopologicalSpace A] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [ChartedSpace A Y]
  {I : ModelWithCorners ℝ E' A} {y : Y} {n k : Z 3}


open Geo.Singular
def freeBase (m : Y → P6.Dual) (W : Finset (Z 3)) := range m ∩ strict W
def freeLink (m : Y → P6.Dual) (W : Finset (Z 3)) := m ⁻¹' strict W

theorem free_iff (p : Stratified m b W) {x : Y} :
    x ∈ freeLink m W ↔ actives W (m x) = ∅ :=
  (p.interiorLink _ (mem_range_self x)).symm.trans (p.free_iff (mem_range_self x))

theorem orb (p : Stratified m b W) : Chart.Orbit T m (freeBase m W) := by
  refine ⟨p.link.continuous,inter_subset_left,fun g x => p.link.orbit_iff.mpr ⟨g,rfl⟩,
    fun x y h => p.link.orbit_iff.mp h.symm,?_⟩
  intro y hy g e
  have hz : g ∈ MulAction.stabilizer T y := e
  rw [(p.groups y).free.mp ((free_iff p).mp hy.2),Subgroup.mem_bot] at hz
  exact hz

variable [T2Space Y] [ContinuousSMul T Y]

def patch (m : Y → P6.Dual) (W : Finset (Z 3)) (y : Y) : Prop :=
  ∃ O, IsOpen O ∧ m y ∈ O ∧ Chart.Move m (freeBase m W) O

theorem free_patch (p : Stratified m b W) (j : Product I m y) : patch m W y :=
  ⟨j.O,j.op,j.center,Chart.section_move (orb p) j.sectionMap
    (j.section_smooth.continuousOn.mono inter_subset_right)
    (fun _ hv => (j.section_at _ hv.2 hv.1.1).2)⟩

def straight (z : ℂ) : ℂ := (‖z‖ : ℂ)

@[simp] theorem straight_invariant (u : Circle) (z : ℂ) :
    straight (u * z) = straight z := by simp [straight]

theorem straight_rotation (z : ℂ) : ∃ u : Circle, (u : ℂ) * z = straight z :=
  P6.rotate (by simp [P6.energy,straight])

theorem side_patch (p : Stratified m b W) (s : Side I m W y n) : patch m W y := by
  let r := fun x => ((1:P3.K2),(s.f.symm x).2.1,straight (s.f.symm x).2.2)
  have pt (x) (hx : x ∈ s.f.target) : ∃ g : T, r x = s.f.symm (g • x) := by
    obtain ⟨u,hu⟩ := straight_rotation (s.f.symm x).2.2
    refine ⟨s.split.symm ((s.f.symm x).1⁻¹,u),?_⟩
    rw [s.inverse _ _ hx,MulEquiv.apply_symm_apply]
    simp only [r,inv_mul_cancel,hu]
  have hm (x) (hx : x ∈ s.f.target) : r x ∈ s.f.source := by
    obtain ⟨g,e⟩ := pt x hx
    rw [e]
    exact s.f.map_target (s.stable g hx)
  refine Chart.gauge (orb p) s.f.open_target s.center (fun _ _ h => p.link.nhds h)
    (s.f ∘ r) (s.f.toOpenPartialHomeomorph.continuousOn.comp ?_ hm) ?_ ?_
  · have hc := s.f.symm.toOpenPartialHomeomorph.continuousOn
    exact continuousOn_const.prodMk (hc.snd.fst.prodMk
      (Complex.continuous_ofReal.comp_continuousOn hc.snd.snd.norm))
  · intro x hx
    obtain ⟨g,e⟩ := pt x hx
    rw [Function.comp_apply,e,show s.f (s.f.symm (g • x)) = g • x from s.f.right_inv (s.stable g hx)]
    exact (orb p).stable _ _
  · intro g x hx
    simp only [Function.comp_apply,r,s.inverse _ _ hx,straight_invariant]

theorem corner_patch (p : Stratified m b W) (c : Corner I m W y n k) : patch m W y := by
  let r := fun x => ((1:Circle),straight (c.j.e x).2.1,straight (c.j.e x).2.2)
  have pt (x) (hx : x ∈ c.j.e.source) : ∃ g : T, r x = c.j.e (g • x) := by
    obtain ⟨u,hu⟩ := straight_rotation (c.j.e x).2.1
    obtain ⟨v,hv⟩ := straight_rotation (c.j.e x).2.2
    refine ⟨c.j.split.symm ((c.j.e x).1⁻¹,u,v),?_⟩
    rw [c.j.equiv _ _ hx,MulEquiv.apply_symm_apply]
    simp only [r,P6.act,inv_mul_cancel,hu,hv]
  have hm (x) (hx : x ∈ c.j.e.source) : r x ∈ c.j.e.target := by
    obtain ⟨g,e⟩ := pt x hx
    rw [e]
    exact c.j.e.map_source (c.j.inv g x hx)
  refine Chart.gauge (orb p) c.j.e.open_source (c.domain.symm ▸ c.center)
    (fun _ _ h => p.link.nhds h) (c.j.e.symm ∘ r)
    (c.j.e.symm.continuousOn.comp ?_ hm) ?_ ?_
  · have hc := c.j.e.continuousOn
    exact continuousOn_const.prodMk
      ((Complex.continuous_ofReal.comp_continuousOn hc.snd.fst.norm).prodMk
      (Complex.continuous_ofReal.comp_continuousOn hc.snd.snd.norm))
  · intro x hx
    obtain ⟨g,e⟩ := pt x hx
    rw [Function.comp_apply,e,c.j.e.left_inv (c.j.inv g x hx)]
    exact (orb p).stable _ _
  · intro g x hx
    simp only [Function.comp_apply,r,c.j.equiv _ _ hx,P6.act,straight_invariant]

theorem strict_convex (W : Finset (Z 3)) : Convex ℝ (strict W) := by
  intro x hx y hy a d ha hd e n hn
  change 0 < a * x (ivec n) + d * y (ivec n)
  exact (convex_Ioi (𝕜 := ℝ) (0:ℝ)) (hx n hn) (hy n hn) ha hd e

theorem trivialize (p : Stratified m b W) (charts : ∀ y, patch m W y) :
    (∃ s : freeBase m W → Y, Continuous s ∧ ∀ x, m (s x) = x.val) ∧
    ∃ P : Y → T, ContinuousOn P (freeLink m W) ∧
      ∀ g : T, ∀ y ∈ freeLink m W, P (g • y) = g * P y := by
  obtain ⟨z,hz,_,hi⟩ := p.full
  have iz : z ∈ strict W := p.interiorCone ▸ hi
  let H := fun r : P6.Dual × ℝ => (1-r.2) • z + r.2 • r.1
  have hc : Continuous H := by unfold H; fun_prop
  have k' (v) (h : v ∈ range m) (t : ℝ) (ht : t ∈ Icc 0 1) : H (v,t) ∈ range m :=
    p.link.convex hz h (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hv (v) (h : v ∈ freeBase m W) (t : ℝ) (ht : t ∈ Icc 0 1) :
      H (v,t) ∈ freeBase m W :=
    ⟨k' v h.1 t ht,strict_convex W iz h.2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)⟩
  have mov (v) (h : v ∈ range m) (t : ℝ) (ht : t ∈ Icc 0 1) :
      ∃ O, IsOpen O ∧ H (v,t) ∈ O ∧ Chart.Move m (freeBase m W) O := by
    obtain ⟨y,e⟩ := k' v h t ht
    rw [← e]
    exact charts y
  have h0 : ∃ y, ∀ v ∈ freeBase m W, H (v,0) = m y := by
    obtain ⟨y,e⟩ := hz
    exact ⟨y,fun _ _ => by simp [H,e]⟩
  obtain ⟨s,cs,es⟩ := Chart.section_of_contraction p.link.compact inter_subset_left
    hc hv mov h0 (fun x _ => by simp [H])
  obtain ⟨P,cp,ep⟩ := Chart.phases (orb p) s cs es
  exact ⟨⟨s,cs,es⟩,P,cp.mono (fun x h => ⟨mem_range_self x,h⟩),
    fun g y hy => ep g y ⟨mem_range_self y,hy⟩⟩

end Extremal
#print axioms Extremal.trivialize
