import Results.GPathSolved
import Results.CompactCriterion
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter Input Label
open PentagonToric (Vec)
open scoped Topology ContDiff
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 440000


namespace JunctionScale
open ConeHessian

variable {K : Set Plane} {f : Plane → ℝ} {p : Plane → Plane} {c : ℝ}

theorem scaling (P : Primal K f p) (S : Solution (interior K))
    (hq : ∀ x, S.q x = p ((1/3:ℝ) • x)) (hf : ∀ x, S.ψ x = 3 * f ((1/3:ℝ) • x) - c) :
    S.potential = (fun x => f x - c/3) ∧ S.grad = p ∧
    (∀ x, S.hess x = LinearMap.toMatrix' (fderiv ℝ p x).toLinearMap) ∧
    (∀ x, S.H x = (1/3:ℝ) • LinearMap.toMatrix' (fderiv ℝ p ((1/3:ℝ) • x)).toLinearMap) := by
  have e (x : Plane) : (1/3:ℝ) • ((3:ℝ) • x) = x := by rw [smul_smul]; norm_num
  have hg : S.grad = p := by funext x; rw [Solution.grad,hq,e]
  have hh (x : Plane) : S.hess x = LinearMap.toMatrix' (fderiv ℝ p x).toLinearMap := by
    ext i j
    let d : Plane := Pi.single j 1
    have h := S.second_scaled.hess x d i
    rw [hg] at h
    have a := h.unique (P.second.hess x d i)
    fin_cases j <;> simpa [step,dot,d,Pi.single_apply] using a
  refine ⟨?_,hg,hh,?_⟩
  · funext x
    rw [Solution.potential,hf,e]
    ring
  · intro x
    rw [← hh,Solution.hess,smul_smul,smul_smul]
    norm_num

theorem rescaled_smooth (hf : ContDiff ℝ ∞ f) (hp : ContDiff ℝ ∞ p) (S : Solution (interior K))
    (hq : ∀ x, S.q x = p ((1/3:ℝ) • x)) (h : ∀ x, S.ψ x = 3 * f ((1/3:ℝ) • x) - c) :
    ContDiff ℝ ∞ S.ψ ∧ ContDiff ℝ ∞ S.q := by
  rw [funext h,funext hq]
  constructor <;> fun_prop

theorem dual_shift (P : Primal K f p) (b : ℝ) (y : Plane) (hy : y ∈ K) :
    Input.dual (fun x => f x - b) y = Input.dual f y + b := by
  refine le_antisymm (ciSup_le ?_) (le_sub_iff_add_le.mp (ciSup_le ?_))
  · intro x
    linarith [fenchel P.growth hy x]
  · intro x
    have h := fenchel (P.shift b).growth hy x
    linarith

theorem dual_rescaled (P : Primal K f p) (S : Solution (interior K))
    (h : ∀ x, S.ψ x = 3 * f ((1/3:ℝ) • x) - c) (y : Plane) (hy : y ∈ K) :
    Input.dual S.ψ y = 3 * Input.dual f y + c := by
  have hu (x : Plane) : dot x y - S.ψ x ≤ 3 * Input.dual f y + c := by
    rw [h]
    have ha := fenchel P.growth hy ((1/3:ℝ) • x)
    simp [dot] at ha ⊢
    linarith
  refine le_antisymm (ciSup_le hu) ?_
  have hb : BddAbove (range fun x => dot x y - S.ψ x) :=
    ⟨_,forall_mem_range.mpr hu⟩
  have hl : Input.dual f y ≤ (Input.dual S.ψ y - c) / 3 := by
    apply ciSup_le
    intro x
    have h1 : dot ((3:ℝ) • x) y - S.ψ ((3:ℝ) • x) ≤ Input.dual S.ψ y :=
      le_ciSup hb ((3:ℝ) • x)
    rw [h,smul_smul,show (1/3:ℝ)*3 = 1 by norm_num,one_smul] at h1
    simp [dot] at h1 ⊢
    linarith
  linarith

variable {ι : Type} [Fintype ι]
    {v : ι → Vec} {F : Fan ι} {z : Plane}
    (height : ∀ i, (v i).2.2 = 1)
    (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (hz : z ∈ interior F.body)

variable [Nonempty ι]
include hv hz in
theorem cone_output (S : Solution (interior (body v z)))
    (h : S.potential = (fun x => f x - c/3)) :
    range (gradient (cone z (fun x => f x - c/3))) = interior (GoodCone.dual v) ∧
    (∀ x, (hessian (cone z (fun x => f x - c/3)) x).det = Real.exp (x 2)) := by
  rw [← h]
  exact ⟨full_gradient F v hv S.second_scaled z hz S.range_grad,S.cone_density z⟩

#print axioms dual_shift
#print axioms dual_rescaled
#print axioms rescaled_smooth
#print axioms scaling
#print axioms cone_output
end JunctionScale
end PolarVolumes.LocalLift
