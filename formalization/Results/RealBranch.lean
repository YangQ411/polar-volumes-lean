import Results.Incidence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

namespace PolarVolumes.Incidence
open PolarVolumes.Fields Set Filter Topology
noncomputable section
variable {ι : Type} [Fintype ι] [Nonempty ι] (σ : Equiv.Perm ι) (a : ι → ℝ × ℝ)

def gap (i : ι) (x : ℝ × ℝ) := 1 - paired (a i) x
def chamber := {x | ∀ i, 0 < gap a i x}
def summand (i : ι) (x : ℝ × ℝ) :=
  det (a i) (a (σ i)) / (gap a i x * gap a (σ i) x)
def objective (x : ℝ × ℝ) := ∑ i, summand σ a i x

omit [Fintype ι] [Nonempty ι] in
lemma gap_cont (i : ι) : Continuous (gap a i) := by unfold gap paired; fun_prop

omit [Nonempty ι] in
lemma chamber_open : IsOpen (chamber a) := by
  simp only [chamber, ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (gap_cont a i))

omit [Nonempty ι] in
lemma objective_cont : ContinuousOn (objective σ a) (chamber a) := by
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_const.div ((gap_cont a i).continuousOn.mul (gap_cont a (σ i)).continuousOn)
  intro x hx
  exact (mul_pos (hx i) (hx (σ i))).ne'

lemma objective_pos (hd : ∀ i, 0 < det (a i) (a (σ i))) (x : ℝ × ℝ) (hx : x ∈ chamber a) :
    0 < objective σ a x := by
  exact Finset.sum_pos (fun i _ => div_pos (hd i) (mul_pos (hx i) (hx _))) Finset.univ_nonempty

omit [Nonempty ι] in
lemma objective_attained (hd : ∀ i, 0 < det (a i) (a (σ i)))
    (hc : IsCompact {x | ∀ i, 0 ≤ 1 - paired (a i) x}) :
    ∃ x ∈ chamber a, IsMinOn (objective σ a) (chamber a) x := by
  have ho : (0:ℝ × ℝ) ∈ chamber a := by intro i; simp [gap,paired]
  let S := {x ∈ chamber a | objective σ a x ≤ objective σ a 0}
  have hoS : (0:ℝ × ℝ) ∈ closure S := subset_closure ⟨ho,le_rfl⟩
  have hT : closure S ⊆ {x | ∀ i, 0 ≤ 1 - paired (a i) x} :=
    closure_minimal (fun _ hx i => (hx.1 i).le) hc.isClosed
  have hi : closure S ⊆ chamber a := by
    intro z hz i
    have hj : 0 ≤ gap a i z := hT hz i
    by_contra hn
    have hzero := le_antisymm (le_of_not_gt hn) hj
    have : NeBot (𝓝[S] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
    have cc : Continuous (fun x => objective σ a 0 * (gap a i x * gap a (σ i) x)) :=
      continuous_const.mul ((gap_cont a i).mul (gap_cont a (σ i)))
    have he : ∀ᶠ x in 𝓝[S] z, objective σ a 0 * (gap a i x * gap a (σ i) x) <
        det (a i) (a (σ i)) :=
      cc.continuousWithinAt.eventually (gt_mem_nhds (by simpa [hzero] using hd i))
    obtain ⟨w,hw,hg⟩ := (Eventually.and (show ∀ᶠ w in 𝓝[S] z, w ∈ S from self_mem_nhdsWithin) he).exists
    have hp := hw.1
    have hl : objective σ a 0 < summand σ a i w :=
      (lt_div_iff₀ (mul_pos (hp i) (hp (σ i)))).mpr hg
    have hh : summand σ a i w ≤ objective σ a w :=
      Finset.single_le_sum (f := fun j => summand σ a j w)
        (fun j _ => (div_pos (hd j) (mul_pos (hp _) (hp _))).le) (Finset.mem_univ i)
    exact hl.not_ge (hh.trans hw.2)
  have hcompact := hc.of_isClosed_subset isClosed_closure hT
  obtain ⟨x,hx,hm⟩ := hcompact.exists_isMinOn ⟨0,hoS⟩ ((objective_cont σ a).mono hi)
  refine ⟨x,hi hx,?_⟩
  intro z hz
  rcases le_total (objective σ a z) (objective σ a 0) with le | le
  · exact hm (subset_closure ⟨hz,le⟩)
  · exact (hm hoS).trans le

omit [Fintype ι] [Nonempty ι] in
lemma edge_value (x : ℝ × ℝ) (i : ι) :
    det (chart a x i) (chart a x (σ i)) = summand σ a i x := by
  simp only [summand,chart,scale,det,gap,Ring.inverse_eq_inv,div_eq_mul_inv,mul_inv_rev]
  ring

omit [Fintype ι] [Nonempty ι] in
lemma moving_edge (x v : ℝ × ℝ) (hx : x ∈ chamber a) (i : ι) :
    HasDerivAt (fun t : ℝ => summand σ a i (x+t • v))
      (det (chart a x i) (chart a x (σ i)) *
        (paired (chart a x i) v + paired (chart a x (σ i)) v)) 0 := by
  have h (j : ι) : HasDerivAt (fun t : ℝ => gap a j (x + t • v)) (-paired (a j) v) 0 := by
    have hf (t : ℝ) : gap a j (x+t • v) = gap a j x + t * (-paired (a j) v) := by
      simp [gap,paired]; ring
    simp_rw [hf]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (-paired (a j) v)).const_add (gap a j x))
  have hd := (hasDerivAt_const (0:ℝ) (det (a i) (a (σ i)))).div ((h i).mul (h (σ i)))
    (by simpa using (mul_pos (hx i) (hx (σ i))).ne')
  have he (j : ι) : paired (chart a x j) v = paired (a j) v / gap a j x := by
    simp only [chart,scale,gap,Ring.inverse_eq_inv,paired,div_eq_mul_inv]
    ring
  rw [edge_value, he, he]
  convert hd using 1
  all_goals try rfl
  simp only [Pi.mul_apply,zero_smul,add_zero,summand]
  have hi := hx i
  have hj := hx (σ i)
  field_simp
  ring

theorem exists_critical (hd : ∀ i, 0 < det (a i) (a (σ i)))
    (hc : IsCompact {x | ∀ i, 0 ≤ 1 - paired (a i) x}) :
    ∃ x, critical σ a x := by
  obtain ⟨x,hx,hm⟩ := objective_attained σ a hd hc
  have hstat (v : ℝ × ℝ) : (∑ i, det (chart a x i) (chart a x (σ i)) *
        (paired (chart a x i) v + paired (chart a x (σ i)) v)) = 0 := by
    have he : IsLocalMin (fun t : ℝ => objective σ a (x+t • v)) 0 := by
      have ht : Continuous (fun t : ℝ => x+t • v) := by fun_prop
      filter_upwards [ht.continuousAt.eventually ((chamber_open a).eventually_mem
        (by simpa using hx : x + (0:ℝ) • v ∈ chamber a))] with t ht
      simpa using hm ht
    exact he.hasDerivAt_eq_zero (HasDerivAt.fun_sum (fun i _ => moving_edge σ a x v hx i))
  refine ⟨x,fun i => isUnit_iff_ne_zero.mpr (hx i).ne',?_,?_,?_⟩
  · unfold mass twiceArea
    simp_rw [edge_value]
    exact isUnit_iff_ne_zero.mpr (mul_pos (by norm_num) (objective_pos σ a hd x hx)).ne'
  · simpa [paired,moment] using hstat (1,0)
  · simpa [paired,moment] using hstat (0,1)

end
end PolarVolumes.Incidence
