import Extremal.TopCorners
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


open Geo.Singular P2T Fwd.Step
set_option synthInstance.maxSize 32768
set_option synthInstance.maxHeartbeats 300000

variable [ContinuousSMul T Y]

omit [ContinuousSMul T Y] in
theorem free_inv (p : Stratified m b W) (g : T) (hy : y ∈ freeLink m W) :
    g • y ∈ freeLink m W := by
  change m (g • y) ∈ strict W
  rwa [(orb p).stable g y]

abbrev overlap (m : Y → P6.Dual) (W : Finset (Z 3)) := freeLink m W ∩ strips m W

def meridianLoop (p : Stratified m b W) {i : W} (a : Meridian m W i) :
    C(Circle,↥(overlap m W)) :=
  ⟨fun u => ⟨a.w u • a.r 1,free_inv p _ a.free,
    mem_iUnion.mpr ⟨i,strip_inv p _ (a.inside _)⟩⟩,by fun_prop⟩

def anchor (p : Stratified m b W) (x : freeLink m W) : C(T,↥(freeLink m W)) :=
  ⟨fun g => ⟨g • x.val,free_inv p _ x.property⟩,by fun_prop⟩

theorem meridian_left (p : Stratified m b W) [PathConnectedSpace (freeLink m W)]
    (x : freeLink m W) {i : W} (a : Meridian m W i) :
    push 1 ((inA (freeLink m W) (strips m W)).comp (meridianLoop p (i := i) a)) =
      push 1 ((anchor p x).comp a.w) := by
  let q := PathConnectedSpace.somePath (⟨a.r 1,a.free⟩ : freeLink m W) x
  exact Fwd.SmallCircle.hom 1
    { toFun := fun z => ⟨a.w z.2 • (q z.1).val,free_inv p _ (q z.1).property⟩
      continuous_toFun := by fun_prop
      map_zero_left := by intro u; apply Subtype.ext; rw [q.source]; rfl
      map_one_left := by intro u; apply Subtype.ext; rw [q.target]; rfl }

theorem meridian_right (p : Stratified m b W) {i : W} (a : Meridian m W i) :
    push 1 ((inB (freeLink m W) (strips m W)).comp (meridianLoop p (i := i) a)) = 0 := by
  let y : strips m W := ⟨a.r 0,mem_iUnion.mpr ⟨i,a.inside 0⟩⟩
  refine Eq.trans (b := push 1 (ContinuousMap.const Circle y)) ?_ (constMap one_ne_zero y)
  symm
  exact Fwd.SmallCircle.hom 1
    { toFun := fun z => ⟨a.w z.2 • a.r z.1,mem_iUnion.mpr ⟨i,strip_inv p _ (a.inside _)⟩⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun u => Subtype.ext (a.fixed u)
      map_one_left := by intro u; rfl }

open scoped Classical in
omit [ContinuousSMul T Y] in
theorem detector (p : Stratified m b W) {i : W} (f : Y → Circle)
    (hf : ContinuousOn f (freeLink m W)) :
    ∃ D : C(↥(overlap m W),Circle), ∀ x, D x = if x.val ∈ strip m W i then f x.val else 1 := by
  classical
  let d (x : ↥(overlap m W)) := if x.val ∈ strip m W i then f x.val else 1
  refine ⟨⟨d,continuous_iff_continuousAt.mpr ?_⟩,fun _ => rfl⟩
  intro x
  obtain ⟨j,hj⟩ := mem_iUnion.mp x.property.2
  have near : ∀ᶠ y : ↥(overlap m W) in 𝓝 x, y.val ∈ strip m W j :=
    continuous_subtype_val.continuousAt ((open_strip p j).mem_nhds hj)
  by_cases e : i = j
  · subst j
    have hc : Continuous (fun y : ↥(overlap m W) => f y.val) :=
      hf.comp_continuous continuous_subtype_val (fun z => z.property.1)
    exact hc.continuousAt.congr (near.mono fun y hy => (if_pos hy).symm)
  · apply (continuousAt_const (y := (1 : Circle))).congr
    exact near.mono fun y hy => (if_neg (fun hi => e (strip_disjoint i j hi hy))).symm

variable [T2Space Y]

theorem facet_bound (p : Stratified m b W) {d : ℕ} (hb : P2Link.betti Y d)
    (charts : ∀ y, patch m W y)
    (side : ∀ y, ∀ n ∈ W, m y ∈ openSide (range m) n → Nonempty (Side I m W y n))
    (corner : ∀ y, m y ∈ (range m).extremePoints ℝ →
      ∃ n k, Nonempty (Corner I m W y n k)) :
    W.card ≤ d + 3 := by
  classical
  have each (i : W) : Nonempty (Meridian m W i) := by
    obtain ⟨v,⟨y,rfl⟩,hz,hs,_⟩ := p.irredundant i i.property
    have e : actives W (m y) = {i.val} := by
      ext j
      rw [mem_actives,Finset.mem_singleton]
      constructor
      · rintro ⟨hj,he⟩
        by_contra diff
        exact (hs j (Finset.mem_erase.mpr ⟨diff,hj⟩)).ne' he
      · rintro rfl
        exact ⟨i.property,hz⟩
    obtain ⟨s⟩ := side y i i.property ((p.side_iff i.property (mem_range_self y)).mpr e)
    exact side_meridian p s
  let a := fun i => Classical.choice (each i)
  let L := fun i => meridianLoop p (i := i) (a i)
  obtain ⟨_,P,cp,ep⟩ := trivialize p charts
  let f (i : W) (x : Y) := (a i).u (P x * (P ((a i).r 1))⁻¹)
  have hf (i) : ContinuousOn (f i) (freeLink m W) :=
    (a i).u.continuous.comp_continuousOn (cp.mul continuousOn_const)
  choose D hD using fun i => detector p (i := i) (f i) (hf i)
  let _ := free_paths p charts
  let x : freeLink m W := Classical.arbitrary _
  rw [← Fintype.card_coe]
  refine meridian_rank (freeLink m W) (strips m W) ((open_strict _).preimage p.link.continuous)
    (isOpen_iUnion (open_strip p)) (deleted_bound p hb corner)
    L D ?_ ?_ (fun i => (a i).w) (anchor p x) (fun i => meridian_left p x (i := i) (a i))
      (fun i => meridian_right p (i := i) (a i))
  · intro i
    apply ContinuousMap.ext
    intro t
    change D i (L i t) = t
    rw [hD,if_pos (show (L i t).val ∈ strip m W i from strip_inv p _ ((a i).inside _))]
    change (a i).u (P ((a i).w t • (a i).r 1) * (P ((a i).r 1))⁻¹) = t
    rw [ep _ _ (a i).free,mul_inv_cancel_right,(a i).left]
  · intro i j e
    refine ⟨1,ContinuousMap.ext ?_⟩
    intro t
    have hj : (L j t).val ∈ strip m W j := strip_inv p _ ((a j).inside _)
    change D i (L j t) = 1
    rw [hD,if_neg (fun hi => e (strip_disjoint i j hi hj))]

end Extremal
#print axioms Extremal.facet_bound
