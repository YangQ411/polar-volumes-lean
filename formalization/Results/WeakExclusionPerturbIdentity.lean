import Results.WeakExclusionPerturbRow

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set Transverse Sublevel
open scoped ContDiff
variable {φ φ₀ u : Plane → ℝ} {K : Set Plane} {p p₀ : Plane → Plane} {t : ℝ}
variable {B F : Plane → Matrix I I ℝ} {σ : Plane → ℝ}

open PolyCore
variable {d : I → I → poly}

lemma elliptic_expanded (d : I → I → poly) (u : poly) (y : Plane) :
    -(elliptic d u).val y = (∑ j, (∑ i, D i (d i j).val y) * D j u.val y) +
      ((Matrix.of fun i j => (d i j).val y) * hm u.val y).trace := by
  have h (i j : I) : (term i j (d i j) u).val y =
      D i (d i j).val y * D j u.val y + (d i j).val y * Hess u.val y j i :=
    d_mul ((PolyCore.smooth (d i j)).differentiable (by simp))
      (D_diff (PolyCore.smooth u) j) i y
  change -(-((term 0 0 (d 0 0) u).val y + (term 0 1 (d 0 1) u).val y +
    (term 1 0 (d 1 0) u).val y + (term 1 1 (d 1 1) u).val y)) = _
  simp [h,Matrix.trace,Matrix.mul_apply,hm,Fin.sum_univ_two]
  ring

theorem perturb_identity (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : ContDiff ℝ ∞ φ₀) (hF : ∀ x, F (p x) = hm φ x)
    (hd : ∀ y ∈ interior K, ∀ i j, (d i j).val y = (σ y • F y + F y * B y * F y) i j)
    (x : Plane)
    (sF : ∀ i j, ContDiffAt ℝ ∞ (fun q => F q i j) (p x))
    (sB : ∀ i j, ContDiffAt ℝ ∞ (fun q => B q i j) (p x))
    (sσ : ContDiffAt ℝ ∞ σ (p x)) (u : poly) :
    let w := mix φ φ₀ t 0
    let V := lift u.val p
    let A := hm φ x;
    -(elliptic d u).val (p x) =
      σ (p x)*weighted w V x + (A * B (p x) * A * hm u.val (p x)).trace +
      ∑ i, driftFull F B σ (p x) i * ∑ j, A i j * val V x j := by
  intro w V A
  have hx : p x ∈ interior K := P.image ▸ mem_range_self x
  have he : Matrix.of (fun i j => (d i j).val (p x)) =
      σ (p x) • A + A * B (p x) * A := by
    ext i j
    rw [Matrix.of_apply,hd _ hx,hF]
  have hv : div V x = (A * hm u.val (p x)).trace := by
    have h (i) : D i (V i) x =
        Hess u.val (p x) i 0 * A 0 i + Hess u.val (p x) i 1 * A 1 i :=
      chain_rule P hφ x (D_diff (PolyCore.smooth u) i _) i
    simp [div,h,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,hm]
    ring
  rw [elliptic_expanded,he,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul,weighted,hv]
  simp only [divRow_perturb P hφ h₀ hF hd x sF sB sσ,hF,Fin.sum_univ_two]
  dsimp only [A,V,w,val,lift,Function.comp_apply]
  ring

#print axioms elliptic_expanded
#print axioms perturb_identity
end PolarVolumes.Gap
