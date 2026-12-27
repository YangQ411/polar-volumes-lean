import Results.RadialFlux
import Results.WeakPathOperator

noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Gap Linearization Linearization.Model PolyCore
open scoped Topology ContDiff Matrix
variable {K : Set Plane} {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}

theorem div_path_flux (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hp : Positive φ) (u : tests) (G : Plane → Plane)
    (hf : ∀ x, G (p x) = hm φ x *ᵥ baseGrad u.val (p x))
    (x : Plane) (hg : DifferentiableAt ℝ G (p x)) :
    planarDiv G (p x) = ((hm φ x)⁻¹ * hm (u.val ∘ p) x).trace := by
  have eq (i : I) : D i (u.val ∘ p) = (fun q => G q i) ∘ p := by
    rw [transported P hφ (fun q _ => (tests_smooth u).contDiffAt) i]
    funext a
    rw [Function.comp_apply,hf]
    simp only [action,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hm,Matrix.of_apply]
    rfl
  let J := LinearMap.toMatrix' (fderiv ℝ G (p x)).toLinearMap
  have hji (i j : I) : J i j = D j (fun q => G q i) (p x) := by
    have h := ((hasFDerivAt_apply (𝕜 := ℝ) i (G (p x))).comp (p x) hg.hasFDerivAt).fderiv
    change fderiv ℝ (fun q => G q i) (p x) = _ at h
    rw [D,h]
    rfl
  have m : hm (u.val ∘ p) x = J * hm φ x := by
    ext i j
    simp only [hm,Matrix.of_apply,Hess,eq,Matrix.mul_apply,Fin.sum_univ_two,hji]
    exact chain_rule P hφ x (differentiableAt_pi.mp hg i) j
  have det : IsUnit (hm φ x).det := by
    apply isUnit_iff_ne_zero.mpr
    have h := (positive_det hφ hp x).2
    rw [Matrix.det_fin_two]
    have hh : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
    simp only [hm,Matrix.of_apply,hh,← sq]
    exact h.ne'
  rw [m,← Matrix.mul_assoc,Matrix.trace_mul_cycle,Matrix.mul_nonsing_inv _ det,Matrix.one_mul]
  rfl

def pathFlux (A : Plane → Mat) (u : tests) (q : Plane) :=
  A q *ᵥ baseGrad u.val q

theorem pathFlux_diff {A : Plane → Mat} (ha : Reg K A) (u : tests) (q : Plane) (hq : q ∈ K) :
    DifferentiableAt ℝ (pathFlux A u) q := by
  apply differentiableAt_pi.mpr
  intro i
  change DifferentiableAt ℝ (fun x => ∑ j, A x i j * D j u.val x) q
  exact DifferentiableAt.fun_sum fun j _ =>
    ((ha q hq i j).differentiableAt (by simp)).mul (D_diff (tests_smooth u) j q)

theorem div_path_ae (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hp : Positive φ) (h₀ : ContDiff ℝ ∞ φ₀)
    {A : Plane → Mat} (ha : Reg K A) (hf : ∀ x, A (p x) = hm φ x)
    {op : tests → Linearization.Model.L K ℝ} (hd : PullbackOperator K φ p op) (u : tests) :
    ∀ᵐ q ∂volume.restrict K, planarDiv (pathFlux A u) q = op u q := by
  apply (path_ae P hφ h₀ _).mpr
  filter_upwards [hd u] with x hx
  rw [hx]
  apply div_path_flux P hφ hp u _ _ x (pathFlux_diff ha u _ (interior_subset (P.image ▸ mem_range_self x)))
  intro a
  rw [pathFlux,hf]

#print axioms div_path_ae
end PolarVolumes.LocalLift
