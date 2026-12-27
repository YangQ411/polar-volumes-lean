import Results.SobolevSecond
noncomputable section
namespace PolarVolumes.LocalLift.Sobolev
open Area MeasureTheory Set Filter Linearization Linearization.Model PolyCore
open scoped Topology ContDiff RealInnerProductSpace Matrix

variable {V : Set Z} {C : Z → Matrix Idx Idx ℝ} {u θ : Z → ℝ}

abbrev Vec4 := Idx → ℝ
abbrev Data4 := Vec4 × ℝ
abbrev Mat4 := Matrix Idx Idx ℝ

def errorTerm (a : ℝ) (M : Mat4) (r q : Vec4) : ℝ :=
  ((Mᵀ *ᵥ r + q) ⬝ᵥ (Mᵀ *ᵥ r + q)) - 2*a*(r ⬝ᵥ q)

lemma complete_square {a : ℝ} (ha : 0 < a) {M : Mat4}
    (hel : ∀ v : Vec4, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v))
    (H r q : Vec4) (j : Idx) :
    a^2 * (H j)^2 ≤ 2*a*((H+r) ⬝ᵥ (M *ᵥ H + q)) + errorTerm a M r q := by
  have hj : H j * H j ≤ H ⬝ᵥ H :=
    Finset.single_le_sum (f:=fun k => H k * H k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  let p := Mᵀ *ᵥ r + q
  have h : 0 ≤ (a • H + p) ⬝ᵥ (a • H + p) :=
    Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  rw [add_dotProduct,dotProduct_add (a • H) (a • H) p,dotProduct_add p (a • H) p,smul_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,dotProduct_comm H p] at h
  simp only [smul_eq_mul] at h
  have hp : p ⬝ᵥ H = r ⬝ᵥ (M *ᵥ H) + H ⬝ᵥ q := by
    rw [show p = Mᵀ *ᵥ r + q from rfl,add_dotProduct,Matrix.mulVec_transpose,
      ← Matrix.dotProduct_mulVec,dotProduct_comm q H]
  rw [hp] at h
  rw [add_dotProduct,dotProduct_add,dotProduct_add,errorTerm]
  change _ ≤ _ + ((p ⬝ᵥ p) - _)
  linarith only [h,mul_le_mul_of_nonneg_left (hel H) ha.le,
    mul_le_mul_of_nonneg_left hj (sq_nonneg a)]

def correction (i : Idx) (C : Z → Mat4) (χ : Z → ℝ) (z : Z) (d : Data4) :=
  χ z • (dCoeff C i z *ᵥ d.1 - Pi.single i d.2)

def cross (i : Idx) (χ : Z → ℝ) (z : Z) (d : Data4) :=
  (2 * d.1 i) • realGrad χ z

def remTerm (i : Idx) (C : Z → Mat4) (χ : Z → ℝ) (a : ℝ) (z : Z) (d : Data4) :=
  errorTerm a (C z) (cross i χ z d) (correction i C χ z d)

def cutoffTest (χ u : Z → ℝ) (i : Idx) (z : Z) :=
  χ z * χ z * part i u z

variable {χ : Z → ℝ}

lemma test_cut (hχ : Test V χ) (hu : ContDiff ℝ ∞ u) (i : Idx) :
    Test V (cutoffTest χ u i) where
  smooth := (hχ.smooth.mul hχ.smooth).mul
    ((hu.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const)
  compact := (hχ.compact.mul_right).mul_right
  inside := (tsupport_mul_subset_left.trans tsupport_mul_subset_left).trans hχ.inside

lemma point_identity (hC : SmoothCoeff V C) (hu : ContDiff ℝ ∞ u)
    (hχ : Test V χ) (i : Idx) {z : Z} (hz : z ∈ V) :
    let d : Data4 := (realGrad u z,divergence C u z)
    let H := χ z • realGrad (part i u) z
    residual i C u (cutoffTest χ u i) z =
      (H + cross i χ z d) ⬝ᵥ (C z *ᵥ H + correction i C χ z d) := by
  intro d H
  have hc (j : Idx) : part j (cutoffTest χ u i) z =
      χ z * (H + cross i χ z d) j := by
    have hh := hχ.smooth.differentiable (by simp) z
    have he := (part_smooth (hu.contDiffAt (x:=z)) i).differentiableAt (by simp)
    have ha := congrArg (fun l : Z →L[ℝ] ℝ => l (axis j)) (fderiv_fun_mul (hh.fun_mul hh) he)
    refine ha.trans ?_
    rw [fderiv_fun_mul hh hh]
    simp only [H,cross,d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,realGrad,part,add_apply,smul_apply]
    ring
  dsimp only [H]
  rw [residual,hc i,correction,Matrix.mulVec_smul,← smul_add,← add_sub_assoc,
    dotProduct_smul, dotProduct_sub,dotProduct_single,smul_eq_mul,mul_sub]
  congr 1
  · rw [dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hc j,part_flux hC hu i j hz,Pi.add_apply]
    simp only [d,H,mul_assoc,Pi.add_apply]
  · simp only [d,H,mul_assoc,Pi.add_apply]

#print axioms complete_square
#print axioms point_identity
end PolarVolumes.LocalLift.Sobolev