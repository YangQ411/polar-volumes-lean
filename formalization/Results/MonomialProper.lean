import Results.Punctured
import Results.MonomialWeights
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace PolarVolumes.Moment

open Set Toric Reduction
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] (v : ι → Vec)

/-- Monomial evaluation restricted to any specified target containing its image. -/
def into (Y : Set (lattice v → ℂ)) (hmem : ∀ x : coneShell v, mono v x.val ∈ Y)
    (x : coneShell v) : Y := ⟨mono v x.val, hmem x⟩

namespace Compactification

variable (Y : Set (lattice v → ℂ))

theorem mono_cont : Continuous (mono v) := by
  apply continuous_pi
  intro a
  unfold mono
  fun_prop

theorem into_cont (hmem : ∀ x : coneShell v, mono v x.val ∈ Y) :
    Continuous (into v Y hmem) :=
  ((mono_cont v).comp continuous_subtype_val).subtype_mk _

theorem mono_scale (a : lattice v) (r : ℝ) (x : ι → ℂ) :
    mono v (stretch r x) a = mono v (fun _ => (r : ℂ)) a * mono v x a := by
  simp only [mono,stretch,mul_pow,Finset.prod_mul_distrib]

omit [Fintype ι] in
theorem scale_twice (r s : ℝ) (x : ι → ℂ) :
    stretch r (stretch s x) = stretch (r*s) x := by
  funext i
  simp [stretch,mul_assoc]

theorem mono_scale_ne (a : lattice v) {r : ℝ} (hr : 0 < r) :
    mono v (fun _ => (r : ℂ)) a ≠ 0 := by
  apply (mono_ne v _ a).mpr
  intro k hk
  exact False.elim (hr.ne' (Complex.ofReal_eq_zero.mp hk))

abbrev Time := Icc (0 : ℝ) 1
abbrev Box := Y × Time × shell v

/-- Closed graph equations for the compactified radius t = r/(1+r). -/
def graph : Set (Box v Y) :=
  {b | ∀ a : lattice v,
    mono v (stretch b.2.1.val b.2.2.val) a =
      mono v (fun _ => ((1-b.2.1.val : ℝ) : ℂ)) a * b.1.val a}

theorem graph_closed : IsClosed (graph v Y) := by
  simp only [graph,ofPred_forall]
  apply isClosed_iInter
  intro a
  apply isClosed_eq
  · apply (continuous_apply a).comp
    apply (mono_cont v).comp
    apply continuous_pi
    intro i
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd)))
  · apply Continuous.mul
    · apply (continuous_apply a).comp
      apply (mono_cont v).comp
      fun_prop
    · exact (continuous_apply a).comp (continuous_subtype_val.comp continuous_fst)

variable (hmem : ∀ x : coneShell v, mono v x.val ∈ Y)
  (hne : ∀ y ∈ Y, ∃ a : lattice v, a ≠ 0 ∧ y a ≠ 0)
  (hn : ∀ x : shell v, ∃ a : lattice v, a ≠ 0 ∧ mono v x.val a ≠ 0)
  (hp : ∀ a : lattice v, a ≠ 0 → ∃ k, 0 < ev (v k) a.val)

include hp in
theorem apex (a : lattice v) (ha : a ≠ 0) : mono v 0 a = 0 := by
  by_contra h
  obtain ⟨k,hk⟩ := hp a ha
  exact hk.ne' ((mono_ne v 0 a).mp h k rfl)

include hne hp in
theorem time_pos (b : graph v Y) : 0 < b.val.2.1.val := by
  refine lt_of_le_of_ne b.val.2.1.property.1 ?_
  intro ht
  obtain ⟨a,ha,hya⟩ := hne _ b.val.1.property
  have he := b.property a
  rw [← ht,sub_zero,show stretch 0 b.val.2.2.val = 0 by funext i; simp [stretch],
    apex v hp a ha] at he
  exact mul_ne_zero (mono_scale_ne v a zero_lt_one) hya he.symm

include hn hp in
theorem gap_pos (b : graph v Y) : 0 < 1-b.val.2.1.val := by
  refine sub_pos.mpr (lt_of_le_of_ne b.val.2.1.property.2 ?_)
  intro ht
  obtain ⟨a,ha,hya⟩ := hn b.val.2.2
  have he := b.property a
  rw [ht,sub_self,show stretch 1 b.val.2.2.val = b.val.2.2.val by funext i; simp [stretch],
    show (fun _ : ι => ((0:ℝ) : ℂ)) = 0 by funext i; simp,apex v hp a ha,
    zero_mul] at he
  exact hya he

def back (hne : ∀ y ∈ Y, ∃ a : lattice v, a ≠ 0 ∧ y a ≠ 0)
    (hn : ∀ x : shell v, ∃ a : lattice v, a ≠ 0 ∧ mono v x.val a ≠ 0)
    (hp : ∀ a : lattice v, a ≠ 0 → ∃ k, 0 < ev (v k) a.val)
    (b : graph v Y) : coneShell v :=
  inflate v (⟨b.val.2.1.val / (1-b.val.2.1.val),div_pos
    (time_pos v Y hne hp b) (gap_pos v Y hn hp b)⟩, b.val.2.2)

theorem back_cont : Continuous (back v Y hne hn hp) := by
  apply (radialHomeo v).symm.continuous.comp
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply Continuous.div
    · fun_prop
    · exact continuous_const.sub (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
    · exact fun b => (gap_pos v Y hn hp b).ne'
  · fun_prop

theorem into_back :
    into v Y hmem ∘ back v Y hne hn hp = Prod.fst ∘
      (Subtype.val : graph v Y → Box v Y) := by
  funext b
  apply Subtype.ext
  funext a
  apply mul_left_cancel₀ (mono_scale_ne v a (gap_pos v Y hn hp b))
  change mono v (fun _ => ((1-b.val.2.1.val : ℝ) : ℂ)) a *
    mono v (stretch (b.val.2.1.val / (1-b.val.2.1.val)) b.val.2.2.val) a = _
  rw [← mono_scale,scale_twice,mul_div_cancel₀ _ (gap_pos v Y hn hp b).ne']
  exact b.property a

include hmem in
theorem back_surj : Function.Surjective (back v Y hne hn hp) := by
  intro x
  let r : ℝ := (radius v x).val
  have hr : 0 < r := radius_pos v x
  have h : 0 < 1+r := by positivity
  let t : Time := ⟨r/(1+r), (div_pos hr h).le,
    ((div_lt_one h).mpr (show r < 1+r by linarith)).le⟩
  have ht : (1-t.val)*r = t.val := by
    change (1-r/(1+r))*r = r/(1+r)
    field_simp
    ring
  have he : stretch (1-t.val) x.val = stretch t.val (normalize v x).val := by
    have hi : stretch r (normalize v x).val = x.val :=
      congrArg Subtype.val (inflate_normalize v x)
    rw [← hi,scale_twice,ht]
  let b : Box v Y := (into v Y hmem x,t,normalize v x)
  have hb : b ∈ graph v Y := by
    intro a
    change mono v (stretch t.val (normalize v x).val) a =
      mono v (fun _ => ((1-t.val : ℝ) : ℂ)) a * mono v x.val a
    rw [← he,mono_scale]
  refine ⟨⟨b,hb⟩,?_⟩
  have hd : t.val / (1-t.val) = r :=
    (div_eq_iff (gap_pos v Y hn hp ⟨b,hb⟩).ne').mpr (by
      change t.val = r * (1-t.val)
      rw [mul_comm,ht])
  have ef : (⟨t.val / (1-t.val),div_pos (time_pos v Y hne hp ⟨b,hb⟩)
      (gap_pos v Y hn hp ⟨b,hb⟩)⟩ : Radius) = radius v x := Subtype.ext hd
  exact (congrArg (fun z => inflate v (z,normalize v x)) ef).trans (inflate_normalize v x)

end Compactification

open Compactification in
/-- Properness over any punctured target containing the monomial image. -/
theorem mono_proper (Y : Set (lattice v → ℂ)) (hmem : ∀ x : coneShell v, mono v x.val ∈ Y)
    (hne : ∀ y ∈ Y, ∃ a : lattice v, a ≠ 0 ∧ y a ≠ 0)
    (hn : ∀ x : shell v, ∃ a : lattice v, a ≠ 0 ∧ mono v x.val a ≠ 0)
    (hp : ∀ a : lattice v, a ≠ 0 → ∃ k, 0 < ev (v k) a.val) :
    IsProperMap (into v Y hmem) := by
  refine isProperMap_of_comp_of_surj (back_cont v Y hne hn hp)
    (into_cont v Y hmem) ?_ (back_surj v Y hmem hne hn hp)
  rw [into_back]
  exact isProperMap_fst_of_compactSpace.comp (graph_closed v Y).isProperMap_subtypeVal

#print axioms Compactification.back_surj
#print axioms Compactification.into_back
#print axioms mono_proper
end PolarVolumes.Moment

