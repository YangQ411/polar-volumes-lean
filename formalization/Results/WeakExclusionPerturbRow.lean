import Results.WeakExclusionPerturbDrift
import Results.WeakPolynomial

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set Transverse Sublevel
open scoped ContDiff
variable {φ φ₀ u : Plane → ℝ} {K : Set Plane} {p p₀ : Plane → Plane} {t : ℝ}
variable {B F : Plane → Matrix I I ℝ} {σ : Plane → ℝ}

open PolyCore

theorem divRow_path (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : ContDiff ℝ ∞ φ₀) (hF : ∀ x, F (p x) = hm φ x) (x : Plane)
    (sF : ∀ i j, ContDiffAt ℝ ∞ (fun q => F q i j) (p x)) (j : I) :
    divRow F (p x) j = -3 * D j (mix φ φ₀ t 0) x := by
  have sy (z : Plane) : Hess φ z 1 0 = Hess φ z 0 1 := commute hφ z 0 1
  have dt : determinant φ = fun z =>
      Hess φ z 0 0 * Hess φ z 1 1 - Hess φ z 0 1 * Hess φ z 1 0 := by
    funext z
    rw [determinant,sy,sq]
  have entry (a b : I) : D j (fun z => Hess φ z a b) x =
      F (p x) 0 b * D 0 (fun q => F q a j) (p x) +
      F (p x) 1 b * D 1 (fun q => F q a j) (p x) := by
    rw [← entry_chain P hφ hF x sF]
    exact commute (D_inf hφ a) x j b
  apply mul_left_cancel₀ (density_pos (mix φ φ₀ t 0) x).ne'
  rw [←density_D (mix_smooth hφ h₀ _ _),←path_det P hφ,dt]
  have h := hess_diff hφ
  rw [d_sub (diff_mul (h 0 0) (h 1 1)) (diff_mul (h 0 1) (h 1 0)),
    d_mul (h 0 0) (h 1 1),d_mul (h 0 1) (h 1 0)]
  rw [entry 0 0,entry 1 1,entry 0 1,entry 1 0]
  simp only [divRow,Fin.sum_univ_two,hF,hm,Matrix.of_apply,sy]
  ring

def driftFull (F B : Plane → Matrix I I ℝ) (σ : Plane → ℝ) (y : Plane) (i : I) :=
  D i σ y + drift F B y i

theorem driftFull_bound (hk : IsCompact K)
    (sF : ∀ y ∈ K, ∀ i j, ContDiffAt ℝ ∞ (fun q => F q i j) y)
    (sB : ∀ y ∈ K, ∀ i j, ContDiffAt ℝ ∞ (fun q => B q i j) y)
    (sσ : ∀ y ∈ K, ContDiffAt ℝ ∞ σ y) :
    ∃ M : ℝ, ∀ y ∈ K, ∀ i, |driftFull F B σ y i| ≤ M := by
  have hd {f : Plane → ℝ} {y} (hf : ContDiffAt ℝ ∞ f y) (i : I) :
      ContinuousAt (D i f) y :=
    (hf.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have h : ContinuousOn (driftFull F B σ) K := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    have h₁ : ContinuousAt (fun z => divRow (fun q => F q * B q) z i) y := by
      simp only [divRow,Fin.sum_univ_two]
      exact (hd (product_smooth (sF y hy) (sB y hy) 0 i) 0).add
        (hd (product_smooth (sF y hy) (sB y hy) 1 i) 1)
    apply (hd (sσ y hy) i).add
    apply h₁.add
    have h₂ (k l) := (sB y hy k l).continuousAt.mul (hd (sF y hy l k) i)
    simp only [Fin.sum_univ_two]
    exact ((h₂ 0 0).add (h₂ 0 1)).add ((h₂ 1 0).add (h₂ 1 1))
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn h
  exact ⟨M,fun y hy i => (Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm (driftFull F B σ y) i).trans (hM y hy))⟩

variable {d : I → I → poly}

theorem divRow_perturb (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : ContDiff ℝ ∞ φ₀) (hF : ∀ x, F (p x) = hm φ x)
    (hd : ∀ y ∈ interior K, ∀ i j, (d i j).val y = (σ y • F y + F y * B y * F y) i j)
    (x : Plane)
    (sF : ∀ i j, ContDiffAt ℝ ∞ (fun q => F q i j) (p x))
    (sB : ∀ i j, ContDiffAt ℝ ∞ (fun q => B q i j) (p x))
    (sσ : ContDiffAt ℝ ∞ σ (p x)) (j : I) :
    (∑ i, D i (d i j).val (p x)) =
      σ (p x)*(-3*D j (mix φ φ₀ t 0) x) + ∑ i, driftFull F B σ (p x) i * F (p x) i j := by
  have hx : p x ∈ interior K := P.image ▸ mem_range_self x
  have hx' := isOpen_interior.mem_nhds hx
  have ds := sσ.differentiableAt (by simp)
  have der (i : I) : D i (d i j).val (p x) =
      D i σ (p x) * F (p x) i j + σ (p x) * D i (fun q => F q i j) (p x) +
      D i (fun q => (F q * B q * F q) i j) (p x) := by
    have he : (d i j).val =ᶠ[𝓝 (p x)] fun q =>
        σ q * F q i j + (F q * B q * F q) i j := by
      filter_upwards [hx'] with y hy using hd y hy i j
    have df := (sF i j).differentiableAt (by simp)
    have dl : DifferentiableAt ℝ (fun q => σ q * F q i j) (p x) := ds.mul df
    have dr : DifferentiableAt ℝ (fun q => (F q * B q * F q) i j) (p x) :=
      (product_smooth (product_smooth sF sB) sF i j).differentiableAt (by simp)
    rw [show D i (d i j).val (p x) = D i (fun q => σ q * F q i j + (F q * B q * F q) i j) (p x)
        from by unfold D; rw [he.fderiv_eq],local_add_D dl dr,local_mul_D ds df]
  rw [← divRow_path P hφ h₀ hF x sF]
  have hs := divRow_sandwich P hφ hF x sF sB j
  simp only [divRow,Fin.sum_univ_two] at hs
  simp only [driftFull,divRow,Fin.sum_univ_two,der]
  linarith only [hs]

#print axioms divRow_path
#print axioms driftFull_bound
#print axioms divRow_perturb
end PolarVolumes.Gap
