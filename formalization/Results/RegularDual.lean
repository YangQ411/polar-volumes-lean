import Results.Clearing

noncomputable section
namespace PolarVolumes.Transverse.Label
open Area GoodCone Set Filter Topology
open PentagonToric (Vec)
open scoped ContDiff
variable {ι : Type} [Fintype ι] (v : ι → Vec) (F : Fan ι) (z : Plane)

def normal (i : ι) : Plane := (3:ℝ) • (F.p i - z)
def G (k : Plane → Plane) (y : Plane) :=
  (∑ i, (1+Real.log (ℓ v z y i)) • normal F z i) + k y

/-- Compact equation, defined even when one or two labels vanish. -/
def Regular (h : Plane → ℝ) (k : Plane → Plane) : Prop :=
  ∀ y ∈ body v z, (expand (fderiv ℝ k y) (normal F z) (ℓ v z y) Finset.univ.toList).disc =
    Real.exp (dot (k y) y - h y + ∑ i, (ℓ v z y i - 1))

variable (hh : ∀ u i, form (v i) u = u.1 + dot (F.p i) u.2)
include hh
omit [Fintype ι] in
lemma affine (i : ι) (y : Plane) : ℓ v z y i = 1 + dot (normal F z i) y := by
  rw [ℓ,hh]
  simp [lift,dot,normal]
  ring

omit [Fintype ι] in
lemma dl (i : ι) (y : Plane) :
    HasFDerivAt (fun x => ℓ v z x i) (cot (normal F z i)) y := by
  simp_rw [affine v F z hh]
  exact (cot (normal F z i)).hasFDerivAt.const_add 1

lemma signs {y} (hy : y ∈ interior (body v z)) (i : ι) : 0 < ℓ v z y i := by
  rw [open_target F v hh z] at hy
  exact mul_pos (by norm_num) (hy i)

lemma differentiate {h : Plane → ℝ} {k : Plane → Plane} {y} (hy : y ∈ interior (body v z))
    (hg : HasFDerivAt h (cot (k y)) y) :
    HasFDerivAt (fun x => entropy v z x + h x) (cot (G v F z k y)) y := by
  have ha (i : ι) : HasFDerivAt (fun x => ℓ v z x i * Real.log (ℓ v z x i))
      ((1 + Real.log (ℓ v z y i)) • cot (normal F z i)) y := by
    have ne := (signs v F z hh hy i).ne'
    have d := dl v F z hh i y
    have m := d.mul (d.log ne)
    simp only [smul_smul,mul_inv_cancel₀ ne,one_smul] at m
    rw [add_smul,one_smul]
    exact m
  have t := (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => ha i)).add hg
  have e : cot (G v F z k y) =
      (∑ i, (1 + Real.log (ℓ v z y i)) • cot (normal F z i)) + cot (k y) := by
    change cotL _ = (∑ i, (1 + Real.log (ℓ v z y i)) • cotL (normal F z i)) + cotL (k y)
    rw [G,map_add,map_sum]
    simp only [map_smul]
  rw [e]
  exact t

lemma dg {k : Plane → Plane} {y} (hy : y ∈ interior (body v z))
    (hk : ContDiffAt ℝ ∞ k y) :
    fderiv ℝ (G v F z k) y =
      (∑ i, (ℓ v z y i)⁻¹ • outer (normal F z i)) + fderiv ℝ k y := by
  have ha (i : ι) : HasFDerivAt (fun x => (1+Real.log (ℓ v z x i)) • normal F z i)
      ((ℓ v z y i)⁻¹ • outer (normal F z i)) y := by
    have d := dl v F z hh i y
    have m := ((d.log (signs v F z hh hy i).ne').const_add 1).smul_const (normal F z i)
    convert m using 1
    ext u j
    simp [outer,mul_assoc]
  exact ((HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => ha i)).add
    (hk.differentiableAt (by simp)).hasFDerivAt).fderiv

lemma smooth_G {k : Plane → Plane} {y} (hy : y ∈ interior (body v z))
    (hk : ContDiffAt ℝ ∞ k y) : ContDiffAt ℝ ∞ (G v F z k) y := by
  refine ContDiffAt.add (ContDiffAt.sum (fun i _ => ?_)) hk
  have hl : ContDiffAt ℝ ∞ (fun x => ℓ v z x i) y := by
    simp_rw [affine v F z hh]
    unfold dot
    fun_prop
  exact (contDiffAt_const.add (hl.log (signs v F z hh hy i).ne')).smul contDiffAt_const

lemma exp_identity (h : Plane → ℝ) (k : Plane → Plane) {y} (hy : y ∈ interior (body v z)) :
    Real.exp (dot (k y) y - h y + ∑ i, (ℓ v z y i - 1)) =
    (∏ i, ℓ v z y i) * Real.exp (dot (G v F z k y) y - (entropy v z y + h y)) := by
  have hp : (∏ i, ℓ v z y i) = Real.exp (∑ i, Real.log (ℓ v z y i)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => (Real.exp_log (signs v F z hh hy i)).symm
  have q : dot (G v F z k y) y = (∑ i, ((ℓ v z y i - 1) +
      ℓ v z y i * Real.log (ℓ v z y i) - Real.log (ℓ v z y i))) + dot (k y) y := by
    rw [show dot (G v F z k y) y = cotL (G v F z k y) y from rfl,G,map_add,map_sum,
      add_apply,sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_apply,smul_eq_mul]
    change (1 + Real.log _) * dot (normal F z i) y = _
    rw [← sub_eq_of_eq_add' (affine v F z hh i y)]
    ring
  rw [hp,← Real.exp_add,q]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  unfold entropy
  congr 1
  ring

variable [Nonempty ι]
def solve (height : ∀ i, (v i).2.2 = 1)
    (hz : z ∈ interior F.body) (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y) (eq : Regular v F z h k) :
    Solution (interior (body v z)) := by
  let C := correct v F height hh z hz h (G v F z k)
    (fun y hy => (dh _ hy).differentiableAt)
    (fun y hy => differentiate v F z hh hy (dh _ (interior_subset hy)))
    (fun y hy => smooth_G v F z hh hy (dk _ (interior_subset hy)))
    (fun y hy => by
      have a := eq y (interior_subset hy)
      rw [cleared _ _ _ (fun i => (signs v F z hh hy i).ne'),exp_identity v F z hh h k hy] at a
      rw [dg v F z hh hy (dk _ (interior_subset hy))]
      exact mul_left_cancel₀ (Finset.prod_pos (fun i _ => signs v F z hh hy i)).ne' a)
  exact (toDual v F height hh z hz C).solution

#print axioms solve
end PolarVolumes.Transverse.Label
