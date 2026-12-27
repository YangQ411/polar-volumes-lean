import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
namespace PolarVolumes.Linearization
open ContinuousLinearMap
open scoped RealInnerProductSpace
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A compact perturbation of the identity is an isomorphism if its kernel is zero. -/
theorem fredholm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : X →L[ℝ] X) (hc : IsCompactOperator T)
    (h : ∀ x, T x = x → x = 0) :
    Function.Bijective ((1 - T : X →L[ℝ] X) : X → X) := by
  rcases hc.hasEigenvalue_or_mem_resolventSet (one_ne_zero (α := ℝ)) with he|hr
  · obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    have ex : T x = x := by simpa using hx.apply_eq_smul
    exact False.elim (hx.2 (h x ex))
  · rw [spectrum.mem_resolventSet_iff,map_one,ContinuousLinearMap.isUnit_iff_bijective] at hr
    exact hr

variable (J : E →L[ℝ] H) (e : E) (m : E →L[ℝ] ℝ) (r : ℝ)

/-- E carries the sum of the Dirichlet and L² products. -/
def energy (x y : E) : ℝ := ⟪x,y⟫ - ⟪J x,J y⟫

def perturb : E × ℝ →L[ℝ] E × ℝ :=
  let p := fst ℝ E ℝ
  let q := snd ℝ E ℝ
  let a := ((r+1) • ((adjoint J).comp (J.comp p))) - q.smulRight e
  a.prod (q - m.comp p)

theorem perturb_apply (x : E × ℝ) :
    perturb J e m r x = ((r+1) • adjoint J (J x.1) - x.2 • e,x.2 - m x.1) := rfl

theorem compact (hc : IsCompactOperator J) : IsCompactOperator (perturb J e m r) := by
  let p := fst ℝ E ℝ
  let q := snd ℝ E ℝ
  let a := ((r+1) • ((adjoint J).comp (J.comp p))) - q.smulRight e
  let b := q - m.comp p
  have hq : IsCompactOperator (q.smulRight e) :=
    (isCompactOperator_of_locallyCompactSpace_rng ((ContinuousLinearMap.id ℝ ℝ).smulRight e)).comp_clm q
  have ha : IsCompactOperator a := ((hc.comp_clm p).clm_comp (adjoint J) |>.smul (r+1)).sub hq
  have hb : IsCompactOperator b := isCompactOperator_of_locallyCompactSpace_dom b
  have h := (ha.clm_comp (inl ℝ E ℝ)).add (hb.clm_comp (inr ℝ E ℝ))
  convert h using 1
  ext x <;> simp [perturb,a,b,p,q]

def augmented := (1 : E × ℝ →L[ℝ] E × ℝ) - perturb J e m r

theorem pair (x : E × ℝ) (y : E) :
    ⟪(augmented J e m r x).1,y⟫ =
      energy J x.1 y - r * ⟪J x.1,J y⟫ + x.2 * ⟪e,y⟫ := by
  simp only [augmented,sub_apply,one_apply_eq_self,perturb_apply,Prod.fst_sub,inner_sub_left,
    real_inner_smul_left,adjoint_inner_left,energy]
  ring

theorem last (x : E × ℝ) : (augmented J e m r x).2 = m x.1 := by
  simp [augmented,perturb_apply]


variable (ce : ∀ y, energy J e y = 0) (me : m e ≠ 0)
    (ker : ∀ x, (∀ y, energy J x y = r * ⟪J x,J y⟫) → ∃ a : ℝ, x = a • e)
include ce me ker

theorem uniqueness (x : E × ℝ) (hx : augmented J e m r x = 0) : x = 0 := by
  have hn : e ≠ 0 := fun h => me (by rw [h,map_zero])
  have he : ⟪e,e⟫ ≠ 0 := fun h => hn (inner_self_eq_zero.mp h)
  have eq (y : E) : energy J x.1 y - r * ⟪J x.1,J y⟫ + x.2 * ⟪e,y⟫ = 0 := by
    rw [← pair,hx]
    simp
  have orth (y) : ⟪J e,J y⟫ = ⟪e,y⟫ := (sub_eq_zero.mp (ce y)).symm
  have ex : x.2 * ⟪e,e⟫ = r * ⟪e,x.1⟫ := by
    have h := eq e
    rw [energy,real_inner_comm e x.1,real_inner_comm (J e) (J x.1),orth] at h
    linarith
  let a := ⟪e,x.1⟫ / ⟪e,e⟫
  have ed : x.2 = r * a := by
    unfold a
    rw [← mul_div_assoc,eq_div_iff he]
    exact ex
  obtain ⟨b,hb⟩ := ker (x.1 - a • e) (by
    intro y
    rw [energy,map_sub,map_smul,inner_sub_left,inner_sub_left,real_inner_smul_left,
      real_inner_smul_left,orth]
    have h := eq y
    rw [ed,energy] at h
    linarith)
  have h1 : x.1 = (b+a) • e := by rw [add_smul,← hb,sub_add_cancel]
  have hm := last J e m r x
  rw [hx,h1,map_smul,smul_eq_mul] at hm
  have hz : b+a = 0 := (mul_eq_zero.mp (show (b+a) * m e = 0 from hm.symm)).resolve_right me
  rw [hz,zero_smul] at h1
  rw [h1,inner_zero_right,mul_zero] at ex
  exact Prod.ext h1 ((mul_eq_zero.mp ex).resolve_right he)

theorem bijective (hc : IsCompactOperator J) : Function.Bijective (augmented J e m r) := by
  apply fredholm (perturb J e m r) (compact J e m r hc)
  intro x h
  apply uniqueness J e m r ce me ker
  simp [augmented,h]


variable (hc : IsCompactOperator J)
include hc

/-- Right-hand side f in L² and arbitrary normalization b. The reference mean m
may differ from the current measure defining the L² product. -/
theorem weak_inverse :
    ∃ (T : H × ℝ →L[ℝ] E × ℝ) (C : ℝ), 0 < C ∧
    ∀ (f : H) (b : ℝ), ‖T (f,b)‖ ≤ C * max ‖f‖ ‖b‖ ∧
      ∀ x : E × ℝ, x = T (f,b) ↔ m x.1 = b ∧
        ∀ y : E, -energy J x.1 y + r * ⟪J x.1,J y⟫ - x.2 * ⟪J e,J y⟫ = ⟪f,J y⟫ := by
  have a := bijective J e m r ce me ker hc
  let U := ContinuousLinearEquiv.ofBijective (augmented J e m r)
    (LinearMap.ker_eq_bot.mpr a.1) (LinearMap.range_eq_top.mpr a.2)
  let R : H × ℝ →L[ℝ] E × ℝ :=
    (-(adjoint J).comp (fst ℝ H ℝ)).prod (snd ℝ H ℝ)
  let T := U.symm.toContinuousLinearMap.comp R
  refine ⟨T, ‖T‖ + 1,by positivity,fun f b => ⟨?_,fun x => ?_⟩⟩
  · exact (T.le_opNorm (f,b)).trans
      (mul_le_mul_of_nonneg_right (by linarith : ‖T‖ ≤ ‖T‖+1) (norm_nonneg _))
  have he : x = T (f,b) ↔ U x = R (f,b) := by
    change x = U.symm (R (f,b)) ↔ _
    exact ⟨fun h => (congrArg U h).trans (U.apply_symm_apply _),
      fun h => U.injective (h.trans (U.apply_symm_apply _).symm)⟩
  rw [he]
  change augmented J e m r x = (-adjoint J f,b) ↔ _
  constructor
  · intro h
    refine ⟨by rw [← last J e m r x,h],fun y => ?_⟩
    have k := pair J e m r x y
    rw [h,inner_neg_left,adjoint_inner_left] at k
    have h' : ⟪e,y⟫ = ⟪J e,J y⟫ := sub_eq_zero.mp (ce y)
    rw [h'] at k
    linarith
  rintro ⟨hb,h⟩
  apply Prod.ext
  · apply ext_inner_right ℝ
    intro y
    rw [pair,inner_neg_left,adjoint_inner_left,
      show ⟪e,y⟫ = ⟪J e,J y⟫ from sub_eq_zero.mp (ce y)]
    linarith [h y]
  · exact (last J e m r x).trans hb

#print axioms weak_inverse
end PolarVolumes.Linearization
