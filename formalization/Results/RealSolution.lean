import Results.GradientInjective

noncomputable section
namespace PolarVolumes.Transverse
open Area ConeHessian Set

/-- Data required of a real solution on the whole plane. The open set U is
the image of its gradient. Existence and extension are separate problems. -/
structure Solution (U : Set Plane) where
  ψ : Plane → ℝ
  q : Plane → Plane
  H : Plane → Mat
  differentiable : Differentiable ℝ ψ
  differentiable_q : Differentiable ℝ q
  second : SecondOrder ψ q H
  positive : ∀ s, ∀ a : Plane, a ≠ 0 → 0 < dot (step (H s) a) a
  equation : ∀ s, (H s).det = Real.exp (-ψ s)
  target : range q = U

namespace Solution
variable {U : Set Plane} (S : Solution U)

def potential (s : Plane) := S.ψ ((3:ℝ) • s) / 3
def grad (s : Plane) := S.q ((3:ℝ) • s)
def hess (s : Plane) := (3:ℝ) • S.H ((3:ℝ) • s)

theorem differentiable_potential : Differentiable ℝ S.potential := by
  unfold potential
  have := S.differentiable
  fun_prop

theorem differentiable_grad : Differentiable ℝ S.grad := by
  unfold grad
  have := S.differentiable_q
  fun_prop

theorem range_grad : range S.grad = U := by
  refine Eq.trans ?_ S.target
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨(3:ℝ) • s,rfl⟩
  · rintro ⟨s,rfl⟩
    exact ⟨(3:ℝ)⁻¹ • s,by rw [grad,smul_inv_smul₀ (by norm_num : (3:ℝ) ≠ 0)]⟩

theorem second_scaled : SecondOrder S.potential S.grad S.hess := by
  constructor
  · intro s h
    have hd := (S.second.grad ((3:ℝ) • s) ((3:ℝ) • h)).div_const 3
    have e : dot (S.q ((3:ℝ) • s)) ((3:ℝ) • h) / 3 = dot (S.grad s) h := by
      simp [dot,grad]; ring
    rw [e] at hd
    simpa only [potential,smul_add,smul_comm (3:ℝ) (_ : ℝ)] using hd
  · intro s h i
    have hd := S.second.hess ((3:ℝ) • s) ((3:ℝ) • h) i
    have e : step (S.H ((3:ℝ) • s)) ((3:ℝ) • h) i = step (S.hess s) h i := by
      simp [step,dot,hess]; ring
    rw [e] at hd
    simpa only [grad,smul_add,smul_comm (3:ℝ) (_ : ℝ)] using hd

theorem positive_scaled (s a : Plane) (ha : a ≠ 0) : 0 < dot (step (S.hess s) a) a := by
  have e : dot (step (S.hess s) a) a = 3 * dot (step (S.H ((3:ℝ) • s)) a) a := by
    simp [dot,step,hess]; ring
  rw [e]
  exact mul_pos (by norm_num) (S.positive _ a ha)

theorem equation_scaled (s : Plane) :
    (S.hess s).det = 9 * Real.exp (-3 * S.potential s) := by
  rw [hess,Matrix.det_smul,S.equation,potential]
  simp [show ∀ x : ℝ, -3*(x/3) = -x by intro x; ring]
  norm_num

theorem cone_density (z : Plane) (x : Space) :
    (hessian (cone z S.potential) x).det = Real.exp (x 2) := by
  simpa using (cone_equation S.second_scaled z 9).mp S.equation_scaled x

#print axioms cone_density
#print axioms range_grad
#print axioms positive_scaled
end Solution
end PolarVolumes.Transverse
