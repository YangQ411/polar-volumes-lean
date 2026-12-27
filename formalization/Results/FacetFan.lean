import Results.Model

noncomputable section
namespace PolarVolumes.Incidence
open PolarVolumes.Fields PolarVolumes.Area

namespace Reconstruction

abbrev Row := ℝ × ℝ
def plane (x : Row) : Plane := ![x.1,x.2]

/-- Intersection of the two supporting lines at level one. -/
def meet (p q : Row) : Plane :=
  ![(q.2-p.2)/det p q,(p.1-q.1)/det p q]

theorem deficit (p q r : Row) (h : det p q ≠ 0) :
    1 - dot (meet p q) (plane r) = det (q-p) (r-p) / det p q := by
  simp [meet,plane,dot]
  field_simp
  simp [det]
  ring

theorem incident_left (p q : Row) (h : det p q ≠ 0) :
    dot (meet p q) (plane p) = 1 := by
  have t := deficit p q p h
  rw [sub_self,show det (q-p) 0 = 0 by simp [det],zero_div] at t
  exact (sub_eq_zero.mp t).symm

theorem incident_right (p q : Row) (h : det p q ≠ 0) :
    dot (meet p q) (plane q) = 1 := by
  have t := deficit p q q h
  rw [show det (q-p) (q-p) = 0 by unfold det; ring,zero_div] at t
  exact (sub_eq_zero.mp t).symm

/-- The exact scale of the outward normal determined by the directed edge. -/
def factor (p q r : Row) : ℝ :=
  det (q-p) (r-p) / (det p q * det q r)

theorem edge_formula (p q r : Row) (hp : det p q ≠ 0) (hq : det q r ≠ 0)
    (y : Plane) : wedge y (factor p q r • plane q) =
      dot (meet p q) y - dot (meet q r) y := by
  simp [meet,plane,dot,wedge,factor]
  field_simp
  simp [det]
  ring

variable {ι : Type} (σ : Equiv.Perm ι) (a : ι → Row)

def vertex (i : ι) := meet (a (σ.symm i)) (a i)

def lengthFactor (i : ι) := factor (a (σ.symm i)) (a i) (a (σ i))

variable (h₁ : ∀ i, σ i ≠ i)
  (h₂ : ∀ i, σ (σ i) ≠ i)
  (hd : ∀ i, 0 < det (a i) (a (σ i)))
  (hs : ∀ i j, j ≠ i → j ≠ σ i → 0 < det (a (σ i)-a i) (a j-a i))

include hd in
theorem det_prev (i : ι) : 0 < det (a (σ.symm i)) (a i) := by
  simpa using hd (σ.symm i)

include h₁ h₂ hd hs in
theorem factor_pos (i : ι) : 0 < lengthFactor σ a i := by
  apply div_pos _ (mul_pos (det_prev σ a hd i) (hd i))
  have h : σ i ≠ σ.symm i := fun e => h₂ i ((congrArg σ e).trans (σ.apply_symm_apply i))
  simpa using hs (σ.symm i) (σ i) h (by simpa using h₁ i)

include hd in
theorem vertex_self (i : ι) : dot (vertex σ a i) (plane (a i)) = 1 :=
  incident_right _ _ (det_prev σ a hd i).ne'

include hd in
theorem vertex_next (i : ι) : dot (vertex σ a (σ i)) (plane (a i)) = 1 := by
  simp only [vertex,σ.symm_apply_apply]
  exact incident_left _ _ (hd i).ne'

include hd hs in
theorem vertex_strict (i j : ι) (h : i ≠ j) (k : i ≠ σ.symm j) :
    dot (vertex σ a j) (plane (a i)) < 1 := by
  rw [← sub_pos,vertex,deficit _ _ _ (det_prev σ a hd j).ne']
  apply div_pos _ (det_prev σ a hd j)
  simpa using hs (σ.symm j) i k (by simpa using h)

include h₂ hd hs in
theorem vertex_injective : Function.Injective (vertex σ a) := by
  have eq (i j : ι) (e : vertex σ a i = vertex σ a j) (h : i ≠ j) : σ i = j := by
    by_contra hn
    have k : i ≠ σ.symm j := fun he => hn ((congrArg σ he).trans (σ.apply_symm_apply j))
    have lt := vertex_strict σ a hd hs i j h k
    rw [← e,vertex_self σ a hd] at lt
    exact lt_irrefl _ lt
  intro i j e
  by_contra h
  exact h₂ i ((congrArg σ (eq i j e h)).trans (eq j i e.symm (Ne.symm h)))

theorem dot_scale (x y : Plane) (c : ℝ) : dot x (c • y) = c * dot x y := by
  simp [dot]
  ring

theorem wedge_scale (x y : Row) (c d : ℝ) :
    wedge (c • plane x) (d • plane y) = c * d * det x y := by
  simp [wedge,plane,det]
  ring

def build (h₁ : ∀ i, σ i ≠ i)
    (h₂ : ∀ i, σ (σ i) ≠ i)
    (hd : ∀ i, 0 < det (a i) (a (σ i)))
    (hs : ∀ i j, j ≠ i → j ≠ σ i → 0 < det (a (σ i)-a i) (a j-a i)) : Fan ι where
  p := vertex σ a
  u i := lengthFactor σ a i • plane (a i)
  prev := σ.symm
  next := σ
  inj := vertex_injective σ a h₂ hd hs
  rot i y := by
    simp only [vertex,lengthFactor,σ.symm_apply_apply]
    exact edge_formula _ _ _ (det_prev σ a hd i).ne' (hd i).ne' y
  ends := σ.apply_symm_apply
  face i := by
    rw [dot_scale,dot_scale,vertex_next σ a hd,vertex_self σ a hd]
  support i j := by
    rw [dot_scale,dot_scale,vertex_self σ a hd]
    apply mul_le_mul_of_nonneg_left _ (factor_pos σ a h₁ h₂ hd hs i).le
    by_cases e : i = j
    · rw [e,vertex_self σ a hd]
    by_cases k : i = σ.symm j
    · have ek : j = σ i := by rw [k,σ.apply_symm_apply]
      rw [ek,vertex_next σ a hd]
    exact (vertex_strict σ a hd hs i j e k).le
  pos i := by
    rw [wedge_scale]
    exact mul_pos (mul_pos (factor_pos σ a h₁ h₂ hd hs _)
      (factor_pos σ a h₁ h₂ hd hs _)) (det_prev σ a hd i)

include h₁ h₂ hd hs in
theorem slack_origin (i : ι) :
    (build σ a h₁ h₂ hd hs).slack i 0 = lengthFactor σ a i := by
  change dot (vertex σ a i) (lengthFactor σ a i • plane (a i)) -
    dot 0 (lengthFactor σ a i • plane (a i)) = _
  rw [dot_scale,dot_scale,vertex_self σ a hd]
  simp [dot]

end Reconstruction

open Reconstruction in
theorem fan_of_facets {ι : Type} [Fintype ι] [Nonempty ι]
    (σ : Equiv.Perm ι) (a : ι → ℝ × ℝ)
    (h₁ : ∀ i, σ i ≠ i)
    (h₂ : ∀ i, σ (σ i) ≠ i)
    (hd : ∀ i, 0 < det (a i) (a (σ i)))
    (hs : ∀ i j, j ≠ i → j ≠ σ i → 0 < det (a (σ i)-a i) (a j-a i)) :
    ∃ F : Fan ι, cyclic F = σ ∧ (0 : Plane) ∈ interior F.body ∧ facets F 0 = a := by
  refine ⟨build σ a h₁ h₂ hd hs,Equiv.ext (fun _ => rfl),?_,?_⟩
  · apply (Fan.interior_iff _ _).mpr
    intro i
    rw [slack_origin]
    exact factor_pos σ a h₁ h₂ hd hs i
  · funext i
    unfold facets Fan.normal
    rw [slack_origin]
    change xy ((lengthFactor σ a i)⁻¹ • (lengthFactor σ a i • plane (a i))) = _
    rw [inv_smul_smul₀ (factor_pos σ a h₁ h₂ hd hs i).ne']
    simp [xy,plane]

#print axioms fan_of_facets
end PolarVolumes.Incidence
