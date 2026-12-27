import Results.OperatorGraphPolynomialFlux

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

include P hφ hF hB hσ hp hd in
theorem elliptic_form (u v : poly) :
    ⟪massMap P.compact (elliptic d u),massMap P.compact v⟫ =
      ∫ x, density (mix φ φ₀ t 0) x * energyPoly d u v (p x) := by
  rw [← path_integral P hφ (energyPoly d u v),L2.inner_def]
  have h : energyPoly d u v = fun y =>
      Gap.div (polyFlux d u v) y + v.val y * (elliptic d u).val y := by
    funext y
    rw [polyFlux_div,sub_add_cancel]
  have hi : Continuous (Gap.div (polyFlux d u v)) :=
    (D_inf (polyFlux_smooth d u v 0) 0).continuous.add
      (D_inf (polyFlux_smooth d u v 1) 1).continuous
  have hj : Continuous (fun y => v.val y * (elliptic d u).val y) :=
    (smooth v).continuous.mul (smooth (elliptic d u)).continuous
  rw [h,integral_add (hi.continuousOn.integrableOn_compact P.compact)
    (hj.continuousOn.integrableOn_compact P.compact),
    polyFlux_integral P hφ d F B σ hF hB hσ hp hd,zero_add]
  apply integral_congr_ae
  filter_upwards [massMap_ae P.compact (elliptic d u),massMap_ae P.compact v] with y hu hv
  rw [hu,hv,Real.inner_apply,mul_comm]

include P hφ hF hB hσ hp hd in
theorem elliptic_symmetric
    (hsym : ∀ x i j, (d i j).val (p x) = (d j i).val (p x)) (u v : poly) :
    ⟪massMap P.compact (elliptic d u),massMap P.compact v⟫ =
    ⟪massMap P.compact u,massMap P.compact (elliptic d v)⟫ := by
  rw [real_inner_comm (massMap P.compact (elliptic d v)) (massMap P.compact u),
    elliptic_form P hφ d F B σ hF hB hσ hp hd,elliptic_form P hφ d F B σ hF hB hσ hp hd]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [energyPoly,Fin.sum_univ_two,hsym x 1 0]
  ring

include P hφ hF hB hσ hp hd in
theorem elliptic_nonneg
    (hpos : ∀ x (z : Plane), 0 ≤ ∑ i, z i * ∑ j, (d i j).val (p x) * z j) (u : poly) :
    0 ≤ ⟪massMap P.compact (elliptic d u),massMap P.compact u⟫ := by
  rw [elliptic_form P hφ d F B σ hF hB hσ hp hd]
  exact integral_nonneg fun x => mul_nonneg (density_pos _ _).le (hpos x (gradPoly u (p x)))

#print axioms elliptic_form
#print axioms elliptic_symmetric
#print axioms elliptic_nonneg
end PolarVolumes.PolyCore