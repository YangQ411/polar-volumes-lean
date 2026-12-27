import Results.OperatorGraphPolynomialPiola

noncomputable section
namespace PolarVolumes.PolyCore
open Area MeasureTheory Set Filter Transverse Gap Linearization.Model
open scoped Topology ContDiff RealInnerProductSpace Matrix
variable {K : Set Plane} {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}
variable (P : Sublevel.AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
variable (d : I → I → poly) (F B : Plane → Matrix I I ℝ) (σ : Plane → ℝ)
  (hF : ∀ y ∈ K, ∀ i j, ContDiffAt ℝ ∞ (fun q => F q i j) y)
  (hB : ∀ y ∈ K, ∀ i j, ContDiffAt ℝ ∞ (fun q => B q i j) y)
  (hσ : ∀ y ∈ K, ContDiffAt ℝ ∞ σ y)
  (hp : ∀ x, F (p x) = hm φ x)
  (hd : ∀ y ∈ interior K, ∀ i j, (d i j).val y = (σ y • F y + F y * B y * F y) i j)

def gradPoly (u : poly) (y : Plane) : Plane := fun i => D i u.val y

def polyFlux (u v : poly) : VF :=
  fun i y => v.val y * ((d i 0).val y * D 0 u.val y + (d i 1).val y * D 1 u.val y)

def energyPoly (u v : poly) (y : Plane) : ℝ :=
  ∑ i, D i v.val y * ∑ j, (d i j).val y * D j u.val y

lemma polyFlux_smooth (u v : poly) : Smooth (polyFlux d u v) := fun i =>
  (smooth v).mul (((smooth (d i 0)).mul (D_inf (smooth u) 0)).add
    ((smooth (d i 1)).mul (D_inf (smooth u) 1)))

lemma polyFlux_div (u v : poly) (y : Plane) :
    Gap.div (polyFlux d u v) y =
      energyPoly d u v y - v.val y * (elliptic d u).val y := by
  have h (i j : I) := diff_mul ((smooth (d i j)).differentiable (by simp)) (D_diff (smooth u) j)
  have he (i : I) : D i (polyFlux d u v i) y =
      D i v.val y * ((d i 0).val y * D 0 u.val y + (d i 1).val y * D 1 u.val y) +
      v.val y * ((term i 0 (d i 0) u).val y + (term i 1 (d i 1) u).val y) := by
    unfold polyFlux
    rw [d_mul ((smooth v).differentiable (by simp)) (diff_add (h _ _) (h _ _)),
      d_add (h _ _) (h _ _)]
    rfl
  have hel : (elliptic d u).val y =
      -((term 0 0 (d 0 0) u).val y + (term 0 1 (d 0 1) u).val y +
        (term 1 0 (d 1 0) u).val y + (term 1 1 (d 1 1) u).val y) := rfl
  rw [Gap.div,he,he,hel]
  simp only [energyPoly,Fin.sum_univ_two]
  ring

include P hφ hF hB hσ hp hd in
theorem polyFlux_integral (u v : poly) :
    (∫ y in K, Gap.div (polyFlux d u v) y) = 0 := by
  let H : VF := fun i y => v.val y *
    ((σ y • gradPoly u y + (B y * F y) *ᵥ gradPoly u y) i)
  have hc (i : I) : ContinuousOn (H i) K := by
    intro y hy
    have cf (j k : I) := (hF y hy j k).continuousAt
    have cb (j k : I) := (hB y hy j k).continuousAt
    have cu (j : I) : ContinuousAt (fun z => gradPoly u z j) y :=
      (D_inf (smooth u) j).continuous.continuousAt
    apply ContinuousAt.continuousWithinAt
    simp only [H,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
      Matrix.mul_apply,Fin.sum_univ_two]
    exact (smooth v).continuous.continuousAt.mul (((hσ y hy).continuousAt.mul (cu i)).add
      (((((cb i 0).mul (cf 0 0)).add ((cb i 1).mul (cf 1 0))).mul (cu 0)).add
       ((((cb i 0).mul (cf 0 1)).add ((cb i 1).mul (cf 1 1))).mul (cu 1))))
  apply piola_integral P hφ (polyFlux_smooth d u v) hc
  intro x
  have hx : p x ∈ interior K := P.image ▸ mem_range_self x
  have h₁ : val (polyFlux d u v) (p x) =
      v.val (p x) • ((σ (p x) • F (p x) + F (p x) * B (p x) * F (p x)) *ᵥ gradPoly u (p x)) := by
    funext i
    simp only [val,polyFlux,hd _ hx,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,
      Fin.sum_univ_two,gradPoly]
  have h₂ : val H (p x) = v.val (p x) •
      (σ (p x) • gradPoly u (p x) + (B (p x) * F (p x)) *ᵥ gradPoly u (p x)) := rfl
  rw [h₁,h₂,← hp,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_smul,
    Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_assoc]

#print axioms polyFlux_div
#print axioms polyFlux_integral
end PolarVolumes.PolyCore