import Results.KernelFree
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Quotient

open scoped ContDiff Topology
noncomputable section
namespace PolarVolumes.Reduction
open Set
open PentagonToric (Vec)
variable {ι : Type} [Fintype ι] (v : ι → Vec)

open PentagonToric (det)
open scoped InnerProductSpace

local instance row_closed : IsClosed (rowSpace v : Set (ι → ℝ)) :=
  (rowSpace v).isClosed_of_finiteDimensional

abbrev Target := ((ι → ℝ) ⧸ rowSpace v) × ℝ

def pack : (ι → ℝ) →L[ℝ] Target v :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => ((rowSpace v).mkQ y, ∑ i, y i)
    map_add' := by intros; simp [Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum] }

def constraint (x : ι → ℂ) : Target v := pack v (squared x)

theorem shell_level (x : ι → ℂ) :
    x ∈ shell v ↔ constraint v x = (0,1) := by
  change ((∀ i, 0 ≤ squared x i) ∧ ∑ i, squared x i = 1) ∧ squared x ∈ rowSpace v ↔
    ((rowSpace v).mkQ (squared x), ∑ i, squared x i) = ((0,1) : Target v)
  have h : ∀ i, 0 ≤ squared x i := fun i => sq_nonneg _
  simp only [Prod.mk.injEq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨h,a.2⟩,a.1⟩⟩

theorem squared_smooth : ContDiff ℝ ⊤ (squared (ι := ι)) := by
  apply contDiff_pi.mpr
  intro i
  exact (show ContDiff ℝ ⊤ (fun x : ι → ℂ => x i) by fun_prop).norm_sq ℝ

theorem constraint_smooth : ContDiff ℝ ⊤ (constraint v) :=
  (pack v).contDiff.comp squared_smooth

theorem squared_range (x : ι → ℂ) (r : ι → ℝ)
    (hr : ∀ i, x i = 0 → r i = 0) :
    ∃ y, (fderiv ℝ squared x) y = r := by
  let y : ι → ℂ := fun i => (r i / (2 * ‖x i‖^2)) • x i
  refine ⟨y, ?_⟩
  have h := (squared_smooth (ι := ι)).differentiable (by simp) x
  funext i
  have hd := ((hasFDerivAt_apply (𝕜 := ℝ) i x).norm_sq).unique
    ((hasFDerivAt_apply (𝕜 := ℝ) i (squared x)).comp x h.hasFDerivAt)
  change ((ContinuousLinearMap.proj i).comp (fderiv ℝ squared x)) y = r i
  rw [← hd]
  change (2:ℕ) • inner ℝ (x i) (y i) = r i
  simp only [y,real_inner_smul_right,real_inner_self_eq_norm_sq,two_smul]
  by_cases hx : x i = 0
  · simp [hx,hr i hx]
  · have hn := norm_ne_zero_iff.mpr hx
    field_simp
    ring

omit [Fintype ι] in
theorem det_row (q w : Vec) :
    (fun i => (det (v i) q w : ℝ)) ∈ rowSpace v := by
  let row (j : Fin 3) (i : ι) := (rays v i j : ℝ)
  have hr (j : Fin 3) : row j ∈ rowSpace v := Submodule.subset_span (mem_range_self j)
  have h := (rowSpace v).add_mem ((rowSpace v).sub_mem
      ((rowSpace v).smul_mem ((q.2.1 : ℝ)*w.2.2-q.2.2*w.2.1) (hr 0))
      ((rowSpace v).smul_mem ((q.1 : ℝ)*w.2.2-q.2.2*w.1) (hr 1)))
      ((rowSpace v).smul_mem ((q.1 : ℝ)*w.2.1-q.2.1*w.1) (hr 2))
  convert h using 2
  simp [det,row,rays]
  ring

omit [Fintype ι] in
theorem match_pair (i j : ι) (w : Vec) (hd : det (v i) (v j) w = 1) (r : ι → ℝ) :
    ∃ z ∈ rowSpace v, z i = r i ∧ z j = r j := by
  have hi : det (v i) (v i) w = 0 := by unfold det; ring
  have hj : det (v j) (v j) w = 0 := by unfold det; ring
  have hji : det (v j) (v i) w = -1 := by
    rw [← hd]; unfold det; ring
  refine ⟨_, (rowSpace v).sub_mem ((rowSpace v).smul_mem (r i) (det_row v (v j) w))
     ((rowSpace v).smul_mem (r j) (det_row v (v i) w)), ?_⟩
  simp [hi,hj,hd,hji]

theorem shell_regular (x : shell v) (i j : ι) (w : Vec) (hd : det (v i) (v j) w = 1)
    (hs : ∀ k, x.val k = 0 → k = i ∨ k = j) :
    Function.Surjective (fderiv ℝ (constraint v) x.val) := by
  rintro ⟨q,a⟩
  obtain ⟨r,rfl⟩ := (rowSpace v).mkQ_surjective q
  obtain ⟨z,hz,hzi,hzj⟩ := match_pair v i j w hd r
  let c := a - ∑ k, (r - z) k
  let t := (r - z) + c • squared x.val
  have ht (k : ι) (hk : x.val k = 0) : t k = 0 := by
    simp only [t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, squared,hk,norm_zero]
    rcases hs k hk with rfl|rfl <;> simp [hzi,hzj]
  obtain ⟨y,hy⟩ := squared_range x.val t ht
  refine ⟨y, ?_⟩
  have df := (pack v).hasFDerivAt.comp x.val
    (((squared_smooth (ι := ι)).differentiable (by simp)) x.val).hasFDerivAt
  change fderiv ℝ (pack v ∘ squared) x.val y = _
  rw [df.fderiv, ContinuousLinearMap.comp_apply, hy]
  change ((rowSpace v).mkQ t, ∑ k, t k) = _
  have hz0 : (rowSpace v).mkQ z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hz
  have hx0 : (rowSpace v).mkQ (squared x.val) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr x.property.2
  apply Prod.ext
  · change (rowSpace v).mkQ t = _
    simp only [t,map_add,map_sub,map_smul,hz0,hx0,smul_zero,sub_zero,add_zero]
  · change ∑ k, t k = a
    simp only [t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, x.property.1.2, c]
    ring

abbrev Tangent (x : ι → ℂ) := (fderiv ℝ (constraint v) x).ker

def LocalPresentation (x : ι → ℂ) : Prop :=
  ∃ e : OpenPartialHomeomorph (ι → ℂ) (Target v × Tangent v x),
    x ∈ e.source ∧ ContDiff ℝ ∞ e ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
    (∀ y, (e y).1 = constraint v y) ∧
    (∀ y, y ∈ shell v ↔ (e y).1 = (0,1))

theorem shell_chart (x : shell v) (hs : Function.Surjective (fderiv ℝ (constraint v) x.val)) :
    LocalPresentation v x.val := by
  let D := fderiv ℝ (constraint v) x.val
  have hd : HasStrictFDerivAt (constraint v) D x.val :=
    (constraint_smooth v).contDiffAt.hasStrictFDerivAt
      (((constraint_smooth v).differentiable (by simp)) x.val).hasFDerivAt (by simp)
  have hr : D.range = ⊤ := LinearMap.range_eq_top.mpr hs
  let hc := D.ker_closedComplemented_of_finiteDimensional_range
  let φ := hd.implicitFunctionDataOfComplemented (constraint v) D hr hc
  have hφ : ContDiff ℝ ⊤ φ.prodFun :=
    (constraint_smooth v).prodMk ((Classical.choose hc).contDiff.comp
      (contDiff_id.sub (contDiff_const (c := x.val))))
  let e := φ.toOpenPartialHomeomorph
  have he : x.val ∈ e.source := φ.pt_mem_toOpenPartialHomeomorph_source
  have hgc : ContDiffAt ℝ ⊤ e.symm (e x.val) :=
    hφ.contDiffAt.to_localInverse φ.hasStrictFDerivAt.hasFDerivAt (by simp)
  obtain ⟨s,hs',ho,hx⟩ := mem_nhds_iff.mp (hgc.eventually (by simp))
  refine ⟨(e.symm.restrOpen s ho).symm, ?_, hφ.of_le le_top, ?_, fun _ => rfl,
    fun y => shell_level v y⟩
  · exact ⟨he,hx⟩
  · intro y hy
    exact ((show ContDiffAt ℝ ⊤ e.symm y from hs' hy.2).of_le le_top).contDiffWithinAt

theorem tangent_dim (x : shell v) (hs : Function.Surjective (fderiv ℝ (constraint v) x.val))
    (hr : Module.finrank ℝ (rowSpace v) = 3) :
    Module.finrank ℝ (Tangent v x.val) = Fintype.card ι + 2 := by
  have hh := (fderiv ℝ (constraint v) x.val).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi_fintype] at hh
  simp only [Target,Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex,
    Finset.sum_const,Finset.card_univ,smul_eq_mul] at hh
  have hq := (rowSpace v).finrank_quotient_add_finrank
  rw [hr, Module.finrank_pi] at hq
  unfold Tangent
  omega

theorem shell_presentation (next : ι → ι) (c : ι → Vec) (hg : GoodCone.good v next)
    (hd : ∀ i, det (v i) (v (next i)) (c i) = 1)
    (hr : Module.finrank ℝ (rowSpace v) = 3) (x : shell v) :
    Function.Surjective (fderiv ℝ (constraint v) x.val) ∧
    LocalPresentation v x.val ∧
    Module.finrank ℝ (Tangent v x.val) = Fintype.card ι + 2 := by
  obtain ⟨i,hi⟩ := shell_support v next hg x
  have hs := shell_regular v x i (next i) (c i) (hd i) hi
  exact ⟨hs,shell_chart v x hs,tangent_dim v x hs hr⟩

namespace Pentagon
open PentagonToric

theorem row_dims : Module.finrank ℝ (rowSpace ray) = 3 := by
  unfold rowSpace
  rw [finrank_span_eq_card]
  · simp
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have h₀ := congrFun hg 0
    have h₁ := congrFun hg 1
    have h₂ := congrFun hg 2
    norm_num [Fin.sum_univ_succ,rays,ray] at h₀ h₁ h₂
    fin_cases j <;> norm_num <;> linarith

theorem regular_coordinates (x : shell ray) :
    Function.Surjective (fderiv ℝ (constraint ray) x.val) ∧
    LocalPresentation ray x.val ∧ Module.finrank ℝ (Tangent ray x.val) = 7 :=
  shell_presentation ray nextIndex completion GoodCone.Pentagon.all_faces
    adjacent_basis_det row_dims x
end Pentagon

namespace Hexagon
open HexagonToric

theorem row_dims : Module.finrank ℝ (rowSpace ray) = 3 := by
  unfold rowSpace
  rw [finrank_span_eq_card]
  · simp
  · apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have h₀ := congrFun hg 0
    have h₁ := congrFun hg 1
    have h₂ := congrFun hg 2
    norm_num [Fin.sum_univ_succ,rays,ray] at h₀ h₁ h₂
    fin_cases j <;> norm_num <;> linarith

theorem regular_coordinates (x : shell ray) :
    Function.Surjective (fderiv ℝ (constraint ray) x.val) ∧
    LocalPresentation ray x.val ∧ Module.finrank ℝ (Tangent ray x.val) = 8 :=
  shell_presentation ray nextIndex completion GoodCone.Hexagon.all_faces
    adjacent_basis_det row_dims x
end Hexagon

end PolarVolumes.Reduction
