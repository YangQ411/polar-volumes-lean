import Results.KernelFree
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace PolarVolumes.Reduction
open Set
open PentagonToric (Vec)

variable {ι : Type} [Fintype ι] (v : ι → Vec)

def coneShell := {x : ι → ℂ | squared x ∈ rowSpace v ∧ x ≠ 0}
abbrev Radius := Ioi (0 : ℝ)
def lengthSq (x : ι → ℂ) := ∑ i, squared x i
def stretch (r : ℝ) (x : ι → ℂ) : ι → ℂ := fun i => (r : ℂ) * x i

theorem lengthSq_pos {x : ι → ℂ} (hx : x ≠ 0) : 0 < lengthSq x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have h : x i ≠ 0 := hi
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr h) _⟩

omit [Fintype ι] in
theorem sq_stretch (r : ℝ) (x : ι → ℂ) : squared (stretch r x) = r^2 • squared x := by
  funext i
  simp [stretch,squared,mul_pow]

theorem ls_stretch (r : ℝ) (x : ι → ℂ) : lengthSq (stretch r x) = r^2 * lengthSq x := by
  simp [lengthSq,sq_stretch,Finset.mul_sum]

def radius (x : coneShell v) : Radius :=
  ⟨Real.sqrt (lengthSq x.val),Real.sqrt_pos.mpr (lengthSq_pos x.property.2)⟩

theorem radius_pos (x : coneShell v) : 0 < (radius v x).val := (radius v x).property

def normalize (x : coneShell v) : shell v :=
  ⟨stretch (radius v x).val⁻¹ x.val, by
    refine ⟨⟨fun i => sq_nonneg _,?_⟩,?_⟩
    · change lengthSq (stretch _ _) = 1
      rw [ls_stretch,inv_pow,radius,Real.sq_sqrt (lengthSq_pos x.property.2).le,
        inv_mul_cancel₀ (lengthSq_pos x.property.2).ne']
    · change squared _ ∈ rowSpace v
      rw [sq_stretch]
      exact (rowSpace v).smul_mem _ x.property.1⟩

def inflate (z : Radius × shell v) : coneShell v :=
  ⟨stretch z.1.val z.2.val, by
    constructor
    · rw [sq_stretch]
      exact (rowSpace v).smul_mem _ z.2.property.2
    · intro e
      have h : lengthSq z.2.val = 1 := z.2.property.1.2
      have he := ls_stretch z.1.val z.2.val
      rw [e,h,mul_one] at he
      have h0 : lengthSq (0 : ι → ℂ) = 0 := by simp [lengthSq,squared]
      exact (pow_pos (show 0 < z.1.val from z.1.property) 2).ne (h0.symm.trans he)⟩

theorem radius_inflate (z : Radius × shell v) : radius v (inflate v z) = z.1 := by
  apply Subtype.ext
  have h : lengthSq z.2.val = 1 := z.2.property.1.2
  change Real.sqrt (lengthSq (stretch _ _)) = _
  rw [ls_stretch,h,mul_one,Real.sqrt_sq (show 0 < z.1.val from z.1.property).le]

theorem normalize_inflate (z : Radius × shell v) : normalize v (inflate v z) = z.2 := by
  apply Subtype.ext
  funext i
  simp only [normalize,radius_inflate]
  simp [inflate,stretch,
    (show 0 < z.1.val from z.1.property).ne']

theorem inflate_normalize (x : coneShell v) : inflate v (radius v x, normalize v x) = x := by
  apply Subtype.ext
  funext i
  simp [inflate,normalize,stretch,(radius_pos v x).ne']

def radialHomeo : coneShell v ≃ₜ Radius × shell v where
  toFun x := (radius v x,normalize v x)
  invFun := inflate v
  left_inv := inflate_normalize v
  right_inv z := Prod.ext (radius_inflate v z) (normalize_inflate v z)
  continuous_toFun := by
    have hc : Continuous (radius v) := by
      apply Continuous.subtype_mk
      apply Continuous.sqrt
      unfold lengthSq squared
      exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).norm.pow 2
    apply Continuous.prodMk hc
    apply Continuous.subtype_mk
    have hi := (continuous_subtype_val.comp hc).inv₀ (fun x => (radius_pos v x).ne')
    apply continuous_pi
    intro i
    exact (Complex.continuous_ofReal.comp hi).mul ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

def coneProjection (x : coneShell v) : Radius × Link v :=
  (radius v x,π v (normalize v x))

theorem coneProjection_open : IsOpenQuotientMap (coneProjection v) :=
  (IsOpenQuotientMap.id.prodMap (π_open v)).comp (radialHomeo v).isOpenQuotientMap

theorem projection_fibres (x y : coneShell v) :
    coneProjection v x = coneProjection v y ↔
      ∃ a : (β v).ker, ∀ i, (AddCircle.toCircle (a.val i) : ℂ) * y.val i = x.val i := by
  rw [coneProjection,coneProjection,Prod.mk.injEq,π_eq]
  constructor
  · rintro ⟨h,⟨a,ha⟩⟩
    refine ⟨a,fun i => ?_⟩
    have hi := congrFun (congrArg Subtype.val ha) i
    simp only [rotate,normalize,h,stretch] at hi
    rw [mul_left_comm] at hi
    exact mul_left_cancel₀ (by exact_mod_cast inv_ne_zero (radius_pos v y).ne') hi
  · rintro ⟨a,ha⟩
    have hs : squared x.val = squared y.val := by
      funext i
      simp [squared,← ha i]
    have h : radius v x = radius v y := by
      apply Subtype.ext
      simp [radius,lengthSq,hs]
    refine ⟨h,a,?_⟩
    apply Subtype.ext
    funext i
    simp only [rotate,normalize,stretch,h]
    rw [mul_left_comm,ha]

/-- The equivalence relation is precisely the coordinate rotation orbits
of the kernel on the punctured zero level, by projection_fibres. -/
abbrev Punctured := Quotient (Setoid.ker (coneProjection v))

def radialProduct : Punctured v ≃ₜ Radius × Link v :=
  Topology.IsQuotientMap.homeomorph (f := (⟨coneProjection v,(coneProjection_open v).continuous⟩ :
    C(coneShell v, Radius × Link v))) (coneProjection_open v).isQuotientMap

end PolarVolumes.Reduction
