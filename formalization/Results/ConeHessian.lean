import Results.ReebSlice
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace PolarVolumes.ConeHessian
open Area Comparison Matrix
abbrev Space := Fin 3 → ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def transverse (z : Plane) (x : Space) : Plane := ![x 0 - z 0*x 2,x 1 - z 1*x 2]
def cone (z : Plane) (φ : Plane → ℝ) (x : Space) :=
  Real.exp (x 2 / 3 + φ (transverse z x))

theorem homogeneous (z : Plane) (φ : Plane → ℝ) (x : Space) (t : ℝ) :
    cone z φ (x + t • direction z) = Real.exp t * cone z φ x := by
  have e : transverse z (x + t • direction z) = transverse z x := by
    funext i
    fin_cases i <;> simp [transverse,direction] <;> ring
  rw [cone,cone,e,← Real.exp_add]
  congr 1
  simp [direction]
  ring

def slope (z q : Plane) (h : Space) := h 2 / 3 + dot q (transverse z h)
def step (H : Mat) (h : Plane) : Plane := fun i => dot (H i) h

structure SecondOrder (φ : Plane → ℝ) (q : Plane → Plane) (H : Plane → Mat) : Prop where
  grad : ∀ s h, HasDerivAt (fun t : ℝ => φ (s + t • h)) (dot (q s) h) 0
  hess : ∀ s h i, HasDerivAt (fun t : ℝ => q (s + t • h) i) (step (H s) h i) 0

theorem transverse_shift (z : Plane) (x h : Space) (t : ℝ) :
    transverse z (x + t • h) = transverse z x + t • transverse z h := by
  funext i
  fin_cases i <;> simp [transverse] <;> ring

variable {φ : Plane → ℝ} {q : Plane → Plane} {H : Plane → Mat}

theorem cone_grad (c : SecondOrder φ q H) (z : Plane) (x h : Space) :
    HasDerivAt (fun t : ℝ => cone z φ (x+t • h))
      (cone z φ x * slope z (q (transverse z x)) h) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => (x 2 + t*h 2) / 3) (h 2 / 3) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (h 2)).const_add (x 2)).div_const 3)
  have h₂ := c.grad (transverse z x) (transverse z h)
  simpa [cone,transverse_shift,slope] using (h₁.add h₂).exp

def direct (f : Space → ℝ) (h x : Space) := deriv (fun t : ℝ => f (x + t • h)) 0

theorem cone_direct (c : SecondOrder φ q H) (z : Plane) (h x : Space) :
    direct (cone z φ) h x = cone z φ x * slope z (q (transverse z x)) h :=
  (cone_grad c z x h).deriv

def entry (z q : Plane) (H : Mat) (h k : Space) :=
  slope z q k * slope z q h + dot (step H (transverse z k)) (transverse z h)

theorem cone_mixed (c : SecondOrder φ q H) (z : Plane) (h k x : Space) :
    HasDerivAt (fun t : ℝ => direct (cone z φ) h (x+t • k))
      (cone z φ x * entry z (q (transverse z x)) (H (transverse z x)) h k) 0 := by
  have hg := c.hess (transverse z x) (transverse z k)
  have hl : HasDerivAt (fun t : ℝ => slope z (q (transverse z (x+t • k))) h)
      (dot (step (H (transverse z x)) (transverse z k)) (transverse z h)) 0 := by
    simpa only [slope,transverse_shift,dot,Pi.add_apply] using!
      (((hg 0).mul_const (transverse z h 0)).add ((hg 1).mul_const
        (transverse z h 1))).const_add (h 2 / 3)
  simp_rw [cone_direct c]
  simpa [entry,mul_add,mul_assoc] using! (cone_grad c z x k).fun_mul hl

def axis (i : Fin 3) : Space := fun j => if i = j then 1 else 0

def hessian (f : Space → ℝ) (x : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => direct (direct f (axis i)) (axis j) x

def core (z q : Plane) (H : Mat) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => entry z q H (axis i) (axis j)

theorem cone_matrix (c : SecondOrder φ q H) (z : Plane) (x : Space) :
    hessian (cone z φ) x = cone z φ x • core z (q (transverse z x)) (H (transverse z x)) := by
  ext i j
  exact (cone_mixed c z (axis i) (axis j) x).deriv

set_option maxHeartbeats 1400000 in
theorem det_core (z q : Plane) (H : Mat) :
    (core z q H).det = H.det / 9 := by
  simp [core,entry,slope,step,transverse,axis,dot,Matrix.det_fin_three,Matrix.det_fin_two]
  ring

theorem cone_determinant (c : SecondOrder φ q H) (z : Plane) (x : Space) :
    (hessian (cone z φ) x).det =
      Real.exp (x 2 + 3 * φ (transverse z x)) * (H (transverse z x)).det / 9 := by
  rw [cone_matrix c,Matrix.det_smul,det_core,cone,← Real.exp_nat_mul]
  norm_num
  rw [show 3 * (x 2 / 3 + φ (transverse z x)) = x 2 + 3 * φ (transverse z x) by ring]
  ring

theorem cone_equation (c : SecondOrder φ q H) (z : Plane) (C : ℝ) :
    (∀ s, (H s).det = C * Real.exp (-3 * φ s)) ↔
      ∀ x, (hessian (cone z φ) x).det = C / 9 * Real.exp (x 2) := by
  constructor
  · intro h x
    rw [cone_determinant c,h]
    rw [show -3 * φ (transverse z x) = -(3*φ (transverse z x)) by ring,
      Real.exp_neg,Real.exp_add]
    field_simp
  · intro h s
    have e := h ![s 0,s 1,0]
    have es : transverse z ![s 0,s 1,0] = s := by
      funext i
      fin_cases i <;> simp [transverse]
    rw [cone_determinant c,es] at e
    simp at e
    rw [show -3 * φ s = -(3*φ s) by ring,Real.exp_neg]
    field_simp
    linarith


theorem positive_mixed (c : SecondOrder φ q H)
    (hp : ∀ s, ∀ a : Plane, a ≠ 0 → 0 < dot (step (H s) a) a)
    (z : Plane) (h x : Space) (hne : h ≠ 0) :
    0 < direct (direct (cone z φ) h) h x := by
  rw [direct,(cone_mixed c z h h x).deriv]
  apply mul_pos (Real.exp_pos _)
  unfold entry
  by_cases e : transverse z h = 0
  · have hk : h 2 ≠ 0 := by
      intro hk
      have h0 := congrFun e 0
      have h1 := congrFun e 1
      simp [transverse,hk] at h0 h1
      apply hne
      funext i
      fin_cases i <;> simp [hk,h0,h1]
    simp [slope,e,dot]
    exact hk
  exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (hp _ _ e)

/-- The logarithmic gradient, ordered as in the dual cone. -/
def logGradient (f : Space → ℝ) (x : Space) : ℝ × Plane :=
  (direct f (axis 2) x / f x,![direct f (axis 0) x / f x,direct f (axis 1) x / f x])

theorem cone_gradient (c : SecondOrder φ q H) (z : Plane) (x : Space) :
    logGradient (cone z φ) x =
      (1 / 3 - dot z (q (transverse z x)),q (transverse z x)) := by
  have e : cone z φ x ≠ 0 := (Real.exp_pos _).ne'
  have h (i : Fin 3) : direct (cone z φ) (axis i) x / cone z φ x =
      slope z (q (transverse z x)) (axis i) := by
    rw [cone_direct c,mul_div_cancel_left₀ _ e]
  simp only [logGradient,h]
  apply Prod.ext
  · simp [slope,transverse,axis,dot]; ring
  · funext i
    fin_cases i <;> simp [slope,transverse,axis,dot]

theorem gradient_section (c : SecondOrder φ q H) (z : Plane) :
    Set.range (logGradient (cone z φ)) =
      (fun y => (1/3 - dot z y,y)) '' Set.range q := by
  ext u
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,⟨transverse z x,rfl⟩,(cone_gradient c z x).symm⟩
  · rintro ⟨_,⟨s,rfl⟩,rfl⟩
    refine ⟨![s 0,s 1,0],?_⟩
    have es : transverse z ![s 0,s 1,0] = s := by
      funext i
      fin_cases i <;> simp [transverse]
    rw [cone_gradient c,es]

end PolarVolumes.ConeHessian
