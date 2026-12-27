import Results.PentagonToric
import Results.HexagonToric
import Mathlib.Topology.Algebra.ProperAction.Basic
import Results.Rank
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Topology.CompactOpen

noncomputable section
namespace PolarVolumes.Reduction
open Set
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → Vec)

abbrev Phase (ι : Type) := ι → UnitAddCircle
abbrev T := Phase (Fin 3)

def rays (i : ι) : Fin 3 → ℤ := ![(v i).1,(v i).2.1,(v i).2.2]

/-- The image of the transpose of the lifted ray matrix. -/
def rowSpace : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ (range fun k : Fin 3 => fun i => (rays v i k : ℝ))

def simplex (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {r | (∀ i, 0 ≤ r i) ∧ ∑ i, r i = 1}

def radial : Set (ι → ℝ) := simplex ι ∩ (rowSpace v : Set (ι → ℝ))

def squared (x : ι → ℂ) (i : ι) : ℝ := ‖x i‖^2

/-- The Euclidean unit sphere at zero quotient moment value. -/
def shell : Set (ι → ℂ) := {x | squared x ∈ radial v}

omit [Nonempty ι] in
theorem radial_compact : IsCompact (radial v) := by
  have hc : IsClosed (simplex ι) :=
    (isClosed_le (continuous_const (y := (0 : ι → ℝ))) continuous_id).inter
      (isClosed_eq (show Continuous (fun r : ι → ℝ => ∑ i, r i) by fun_prop) continuous_const)
  have hi : simplex ι ⊆ Icc 0 1 := by
    intro r hr
    refine ⟨hr.1, fun i => ?_⟩
    change r i ≤ 1
    rw [← hr.2]
    exact Finset.single_le_sum (fun j _ => hr.1 j) (Finset.mem_univ _)
  exact (isCompact_Icc.of_isClosed_subset hc hi).inter_right
    (rowSpace v).isClosed_of_finiteDimensional

omit [Nonempty ι] in
theorem radial_convex : Convex ℝ (radial v) := by
  refine Convex.inter ?_ (rowSpace v).convex
  intro r hr s hs a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hr.1 i)) (mul_nonneg hb (hs.1 i)),?_⟩
  simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum,hr.2,hs.2,mul_one,hab]

def uniform (_i : ι) : ℝ := (Fintype.card ι : ℝ)⁻¹

theorem uniform_pos (i : ι) : 0 < uniform i := by unfold uniform; positivity

theorem uniform_mem (h : ∀ i, (v i).2.2 = 1) : uniform ∈ radial v := by
  refine ⟨⟨fun i => (uniform_pos i).le, ?_⟩, ?_⟩
  · simp [uniform, nsmul_eq_mul, Fintype.card_ne_zero]
  · have g : (fun i => (rays v i 2 : ℝ)) ∈ rowSpace v :=
      Submodule.subset_span (mem_range_self 2)
    have hs := (rowSpace v).smul_mem (Fintype.card ι : ℝ)⁻¹ g
    change uniform ∈ rowSpace v
    convert hs using 2
    funext i
    simp [rays,uniform,h]

def param (z : (ι → ℝ) × (ι → Circle)) (i : ι) : ℂ :=
  (Real.sqrt (z.1 i) : ℂ) * z.2 i

omit [Fintype ι] [Nonempty ι] in
theorem param_cont : Continuous (param (ι := ι)) := by
  unfold param
  fun_prop

omit [Nonempty ι] in
theorem squared_param (r : ι → ℝ) (hr : r ∈ radial v) (c : ι → Circle) :
    squared (param (r,c)) = r := by
  funext i
  simp [squared,param,Real.sq_sqrt (hr.1.1 i)]

omit [Nonempty ι] in
theorem param_image : param '' (radial v ×ˢ (univ : Set (ι → Circle))) = shell v := by
  ext x
  constructor
  · rintro ⟨⟨r,c⟩,⟨hr,_⟩,rfl⟩
    exact (show squared (param (r,c)) ∈ radial v by rw [squared_param v r hr]; exact hr)
  · intro hx
    refine ⟨(squared x,fun i => Circle.exp (Complex.arg (x i))),⟨hx,mem_univ _⟩,?_⟩
    funext i
    simp only [param,squared,Real.sqrt_sq (norm_nonneg _),Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I _

omit [Nonempty ι] in
theorem shell_compact : IsCompact (shell v) := by
  rw [← param_image]
  exact ((radial_compact v).prod isCompact_univ).image param_cont

theorem shell_connected (h : ∀ i, (v i).2.2 = 1) : IsPathConnected (shell v) := by
  rw [← param_image]
  exact (((radial_convex v).isPathConnected ⟨_,uniform_mem v h⟩).prod
    isPathConnected_univ).image param_cont


section
omit [Nonempty ι]
def β : Phase ι →+ T where
  toFun a k := ∑ i, rays v i k • a i
  map_zero' := by ext k; simp
  map_add' a b := by ext k; simp [smul_add,Finset.sum_add_distrib]

theorem β_cont : Continuous (β v) := by
  change Continuous (fun a : Phase ι => fun k : Fin 3 => ∑ i, rays v i k • a i)
  fun_prop

instance kernel_compact : CompactSpace ↥(β v).ker := by
  apply (isCompact_iff_compactSpace (s := ((β v).ker : Set (Phase ι)))).mp
  exact (isClosed_eq (β_cont v) (continuous_const (y := 0))).isCompact

def rotate (a : Phase ι) (x : shell v) : shell v :=
  ⟨fun i => (AddCircle.toCircle (a i) : ℂ) * x.val i, by
    change squared _ ∈ radial v
    have h : squared (fun i => (AddCircle.toCircle (a i) : ℂ) * x.val i) = squared x.val := by
      funext i
      simp [squared]
    rw [h]; exact x.property⟩

theorem rotate_zero (x : shell v) : rotate v 0 x = x := by
  apply Subtype.ext
  funext i
  simp [rotate]

theorem rotate_add (a b : Phase ι) (x : shell v) :
    rotate v (a+b) x = rotate v a (rotate v b x) := by
  apply Subtype.ext
  funext i
  simp [rotate,AddCircle.toCircle_add,mul_assoc]

theorem rotate_cont : Continuous fun p : Phase ι × shell v => rotate v p.1 p.2 := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply Continuous.mul
  · apply Continuous.subtype_val
    apply AddCircle.continuous_toCircle.comp
    exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)

instance kernel_action : AddAction ↥(β v).ker (shell v) where
  vadd a x := rotate v a.val x
  zero_vadd := rotate_zero v
  add_vadd a b := rotate_add v a.val b.val

instance shell_space : CompactSpace ↥(shell v) :=
  isCompact_iff_compactSpace.mp (shell_compact v)

instance kernel_proper : ProperVAdd ↥(β v).ker (shell v) where
  isProperMap_vadd_pair :=
    (((rotate_cont v).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).prodMk
        continuous_snd).isProperMap

abbrev Link := Quotient (AddAction.orbitRel ↥(β v).ker ↥(shell v))

theorem link_compact : CompactSpace (Link v) := inferInstance

theorem link_hausdorff : T2Space (Link v) := inferInstance

end
theorem link_connected (h : ∀ i, (v i).2.2 = 1) : PathConnectedSpace (Link v) := by
  let : PathConnectedSpace ↥(shell v) :=
    isPathConnected_iff_pathConnectedSpace.mp (shell_connected v h)
  infer_instance

section
omit [Nonempty ι]

theorem rotate_cancel {x : shell v} {a b : Phase ι}
    (h : rotate v a x = rotate v b x) (i : ι) (hn : x.val i ≠ 0) : a i = b i := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  exact mul_right_cancel₀ hn (congrFun (congrArg Subtype.val h) i)

def π : shell v → Link v := Quotient.mk _

theorem π_open : IsOpenQuotientMap (π v) := AddAction.isOpenQuotientMap_quotientMk

theorem π_eq {x y : shell v} :
    π v x = π v y ↔ ∃ a : (β v).ker, rotate v a.val y = x := by
  unfold π
  rw [Quotient.eq, AddAction.orbitRel_apply, AddAction.mem_orbit_iff]
  rfl

def shift (a : Phase ι) : Link v → Link v :=
  Quotient.lift (fun x => π v (rotate v a x)) (by
    intro x y h
    obtain ⟨g,rfl⟩ := (π_eq v).mp (Quotient.sound h)
    apply (π_eq v).mpr
    exact ⟨g, by rw [← rotate_add,← rotate_add,add_comm]⟩)

@[simp]
theorem shift_mk (a : Phase ι) (x : shell v) :
    shift v a (π v x) = π v (rotate v a x) := rfl

theorem shift_cont : Continuous fun p : Phase ι × Link v => shift v p.1 p.2 := by
  apply (IsOpenQuotientMap.id.prodMap (π_open v)).isQuotientMap.continuous_iff.mpr
  exact (π_open v).continuous.comp (rotate_cont v)

theorem shift_zero (x : Link v) : shift v 0 x = x := by
  obtain ⟨y,rfl⟩ := (π_open v).surjective x
  simp [rotate_zero]

theorem shift_add (a b : Phase ι) (x : Link v) :
    shift v (a+b) x = shift v a (shift v b x) := by
  obtain ⟨y,rfl⟩ := (π_open v).surjective x
  simp [rotate_add]

theorem shift_eq {a b : Phase ι} (h : β v a = β v b) (x : Link v) :
    shift v a x = shift v b x := by
  obtain ⟨y,rfl⟩ := (π_open v).surjective x
  rw [shift_mk,shift_mk,π_eq]
  exact ⟨⟨a-b,AddMonoidHom.mem_ker.mpr (by rw [map_sub,h,sub_self])⟩,by
    change rotate v (a-b) _ = _
    rw [← rotate_add,sub_add_cancel]⟩

theorem shift_free (x : shell v) (hx : ∀ i, x.val i ≠ 0) (a b : Phase ι)
    (h : shift v a (π v x) = shift v b (π v x)) : β v a = β v b := by
  obtain ⟨g,hg⟩ := (π_eq v).mp h
  rw [← rotate_add] at hg
  have e : g.val+b = a := funext fun i => rotate_cancel v hg i (hx i)
  rw [← e,map_add, AddMonoidHom.mem_ker.mp g.property,zero_add]


def regular : Set (shell v) := {x | ∀ i, x.val i ≠ 0}

theorem regular_open : IsOpen (regular v) := by
  simp only [regular,ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

def principal : Set (Link v) := π v '' regular v

theorem principal_open : IsOpen (principal v) :=
  (π_open v).isOpenMap _ (regular_open v)
end

theorem regular_dense (h : ∀ i, (v i).2.2 = 1) : Dense (regular v) := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,mem_preimage]
  have hx : x.val ∈ param '' (radial v ×ˢ (univ : Set (ι → Circle))) :=
    (Set.ext_iff.mp (param_image v) x.val).mpr x.property
  obtain ⟨⟨r,c⟩,⟨hr,_⟩,e⟩ := hx
  let u : ℝ → ι → ℝ := fun t => (1-t) • r + t • uniform
  let f : ℝ → ι → ℂ := fun t => param (u t,c)
  have hf : Continuous f := param_cont.comp (show Continuous (fun t : ℝ => (u t,c)) by
    unfold u; fun_prop)
  have hm : MapsTo f (Ioc 0 1) (Subtype.val '' regular v) := by
    intro t ht
    have hu := (radial_convex v) hr (uniform_mem v h) (sub_nonneg.mpr ht.2) ht.1.le
      (sub_add_cancel 1 t)
    have he : squared (f t) = u t := squared_param v (u t) hu c
    refine ⟨⟨f t,show squared (f t) ∈ radial v from he.symm ▸ hu⟩,?_,rfl⟩
    intro i hi
    have hpos : 0 < u t i := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht.2) (hr.1.1 i)) (mul_pos ht.1 (uniform_pos i))
    change f t i = 0 at hi
    rw [← he] at hpos
    simp [squared,hi] at hpos
  have hf0 : f 0 = x.val := by simpa [f,u] using e
  rw [← hf0]
  exact hm.closure hf (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl,zero_le_one⟩)

theorem principal_dense (h : ∀ i, (v i).2.2 = 1) : Dense (principal v) := by
  intro q
  obtain ⟨x,rfl⟩ := (π_open v).surjective q
  exact (show MapsTo (π v) (regular v) (principal v) from
    mapsTo_image _ _).closure (π_open v).continuous (regular_dense v h x)

/-- A continuous right inverse of the map of tori, with no additivity assumption. -/
structure Splitting where
  lift : T → Phase ι
  cont : Continuous lift
  proj : ∀ t, β v (lift t) = t

namespace Splitting
variable {v} (s : Splitting v)

omit [Nonempty ι]

def act (t : T) (x : Link v) : Link v := shift v (s.lift t) x

theorem act_zero (x : Link v) : s.act 0 x = x :=
  (shift_eq v ((s.proj 0).trans (map_zero (β v)).symm) x).trans (shift_zero v x)

theorem act_add (a b : T) (x : Link v) : s.act (a+b) x = s.act a (s.act b x) := by
  unfold act
  rw [← shift_add]
  exact shift_eq v (by rw [map_add,s.proj,s.proj,s.proj]) x

@[instance_reducible] def action : AddAction T (Link v) where
  vadd := s.act
  zero_vadd := s.act_zero
  add_vadd := s.act_add

theorem act_cont : Continuous fun p : T × Link v => s.act p.1 p.2 :=
  (shift_cont v).comp ((s.cont.comp continuous_fst).prodMk continuous_snd)

theorem lifted (a : Phase ι) (x : shell v) :
    s.act (β v a) (π v x) = π v (rotate v a x) :=
  shift_eq v (s.proj _) _

def orbit (x : Link v) (t : T) : Link v := s.act t x

theorem orbit_cont (x : Link v) : Continuous (s.orbit x) :=
  s.act_cont.comp (continuous_id.prodMk continuous_const)

theorem free {x : Link v} (hx : x ∈ principal v) : Function.Injective (s.orbit x) := by
  obtain ⟨y,hy,rfl⟩ := hx
  intro a b hab
  simpa only [s.proj] using shift_free v y hy (s.lift a) (s.lift b) hab

theorem effective (h : ∀ i, (v i).2.2 = 1) [Nonempty ι] {a b : T}
    (e : ∀ x, s.act a x = s.act b x) : a = b := by
  have : PathConnectedSpace (Link v) := link_connected v h
  obtain ⟨x,hx⟩ := (principal_dense v h).nonempty
  exact s.free hx (e x)

end Splitting

def pentagonLift (a : T) : Phase (Fin 5) :=
  ![a 2 - a 0 + 2 • a 1, a 0 - 3 • a 1, a 1, 0, 0]

def hexagonLift (a : T) : Phase (Fin 6) :=
  ![a 0, a 1 - 2 • a 0 - a 2, 2 • a 2 + a 0 - a 1, 0, 0, 0]

def pentagon : Splitting PentagonToric.ray where
  lift := pentagonLift
  cont := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [pentagonLift] <;> fun_prop
  proj := by
    intro t
    funext i
    fin_cases i <;>
      norm_num [β,pentagonLift,rays,PentagonToric.ray,Fin.sum_univ_succ] <;> abel

def hexagon : Splitting HexagonToric.ray where
  lift := hexagonLift
  cont := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [hexagonLift] <;> fun_prop
  proj := by
    intro t
    funext i
    fin_cases i <;>
      norm_num [β,hexagonLift,rays,HexagonToric.ray,Fin.sum_univ_succ] <;> abel

/-- Compact path-connected Hausdorff quotient with an effective continuous action of
the three-torus and an open dense set of free orbits. -/
def LinkProperties (s : Splitting v) : Prop :=
  CompactSpace (Link v) ∧ T2Space (Link v) ∧ PathConnectedSpace (Link v) ∧
  Continuous (fun p : T × Link v => s.act p.1 p.2) ∧
  (∀ a b : T, (∀ x, s.act a x = s.act b x) → a = b) ∧
  IsOpen (principal v) ∧ Dense (principal v) ∧
  ∀ x ∈ principal v, Function.Injective (s.orbit x)

theorem properties (s : Splitting v) (h : ∀ i, (v i).2.2 = 1) :
    LinkProperties v s :=
  ⟨link_compact v,link_hausdorff v,link_connected v h,s.act_cont,
   fun _ _ e => s.effective h e,principal_open v,principal_dense v h,fun _ hx => s.free hx⟩

theorem pentagon_properties : LinkProperties PentagonToric.ray pentagon :=
  properties _ _ PentagonToric.height_one

theorem hexagon_properties : LinkProperties HexagonToric.ray hexagon :=
  properties _ _ HexagonToric.height_one

open Flow

/-- On the principal stratum the orbit closure for the minimizing direction
is homeomorphic to the whole three-torus. -/
theorem pentagon_orbits :
    ∃ z ∈ interior PentagonGeometry.fan.body,
      IsMinOn PentagonGeometry.fan.polarArea (interior PentagonGeometry.fan.body) z ∧
      ∀ x ∈ principal PentagonToric.ray,
        Nonempty (T₃ ≃ₜ ↥(closure (range
          (pentagon.orbit x ∘ flow ![3*z 0,3*z 1,(3:ℝ)])))) := by
  obtain ⟨z,hz,hm,hf,_⟩ := pentagon_minimizer
  refine ⟨z,hz,hm,fun x hx => ?_⟩
  have hc := (pentagon.orbit_cont x).isClosedEmbedding (pentagon.free hx)
  rw [range_comp,hc.closure_image_eq,hf]
  exact ⟨(Homeomorph.Set.univ T₃).symm.trans (hc.toIsEmbedding.homeomorphImage _)⟩

/-- On the principal stratum the orbit closure for the minimizing direction
is homeomorphic to the standard two-torus via the diagonal subgroup. -/
theorem hexagon_orbits :
    ∃ t ∈ Ioo (0 : ℝ) 1, HexagonExact.poly t = 0 ∧
      ![1,3*t] ∈ interior HexagonFan.fan.body ∧
      IsMinOn HexagonFan.fan.polarArea (interior HexagonFan.fan.body) ![1,3*t] ∧
      ∀ x ∈ principal HexagonToric.ray,
        Nonempty (T₂ ≃ₜ ↥(closure (range
          (hexagon.orbit x ∘ flow ![3,9*t,(3:ℝ)])))) := by
  obtain ⟨t,ht,he,hz,hm,hf,_⟩ := hexagon_minimizer
  refine ⟨t,ht,he,hz,hm,fun x hx => ?_⟩
  have hc := (hexagon.orbit_cont x).isClosedEmbedding (hexagon.free hx)
  rw [range_comp,hc.closure_image_eq,hf]
  exact ⟨diagonalHomeomorph.trans (hc.toIsEmbedding.homeomorphImage _)⟩

#print axioms pentagon_properties
#print axioms hexagon_properties
#print axioms Splitting.action
#print axioms Splitting.lifted
#print axioms pentagon_orbits
#print axioms hexagon_orbits
namespace Splitting
variable {v} (s : Splitting v)

/-- The residual action viewed in the compact-open topology. -/
def representation : C(T, C(Link v, Link v)) :=
  ContinuousMap.curry ⟨_,s.act_cont⟩

omit [Nonempty ι] in
theorem acts_by_homeomorphisms (t : T) : IsHomeomorph (s.representation t) := by
  apply isHomeomorph_iff_continuous_bijective.mpr
  refine ⟨(s.representation t).continuous, Function.bijective_iff_has_inverse.mpr
    ⟨s.act (-t),?_,?_⟩⟩
  · intro x
    change s.act (-t) (s.act t x) = x
    rw [← s.act_add,neg_add_cancel,s.act_zero]
  · intro x
    change s.act t (s.act (-t) x) = x
    rw [← s.act_add,add_neg_cancel,s.act_zero]

theorem closed_embedding (h : ∀ i, (v i).2.2 = 1) :
    Topology.IsClosedEmbedding s.representation :=
  s.representation.continuous.isClosedEmbedding fun _ _ e =>
    s.effective h fun x => DFunLike.congr_fun e x

theorem closure_flow (h : ∀ i, (v i).2.2 = 1) (w : Fin 3 → ℝ) :
    closure (range (s.representation ∘ flow w)) =
      s.representation '' closure (range (flow w)) := by
  rw [range_comp,(s.closed_embedding h).closure_image_eq]

end Splitting

theorem pentagon_flow :
    ∃ z ∈ interior PentagonGeometry.fan.body,
      IsMinOn PentagonGeometry.fan.polarArea (interior PentagonGeometry.fan.body) z ∧
      Nonempty (T₃ ≃ₜ ↥(closure (range
        (pentagon.representation ∘ flow ![3*z 0,3*z 1,(3:ℝ)])))) := by
  obtain ⟨z,hz,hm,hf,_⟩ := pentagon_minimizer
  refine ⟨z,hz,hm,?_⟩
  have hc := pentagon.closed_embedding PentagonToric.height_one
  rw [range_comp,hc.closure_image_eq,hf]
  exact ⟨(Homeomorph.Set.univ T₃).symm.trans (hc.toIsEmbedding.homeomorphImage _)⟩

theorem hexagon_flow :
    ∃ t ∈ Ioo (0 : ℝ) 1, HexagonExact.poly t = 0 ∧
      ![1,3*t] ∈ interior HexagonFan.fan.body ∧
      IsMinOn HexagonFan.fan.polarArea (interior HexagonFan.fan.body) ![1,3*t] ∧
      Nonempty (T₂ ≃ₜ ↥(closure (range
        (hexagon.representation ∘ flow ![3,9*t,(3:ℝ)])))) := by
  obtain ⟨t,ht,he,hz,hm,hf,_⟩ := hexagon_minimizer
  refine ⟨t,ht,he,hz,hm,?_⟩
  have hc := hexagon.closed_embedding HexagonToric.height_one
  rw [range_comp,hc.closure_image_eq,hf]
  exact ⟨diagonalHomeomorph.trans (hc.toIsEmbedding.homeomorphImage _)⟩

#print axioms Splitting.acts_by_homeomorphisms
#print axioms Splitting.closure_flow
#print axioms pentagon_flow
#print axioms hexagon_flow
end PolarVolumes.Reduction

