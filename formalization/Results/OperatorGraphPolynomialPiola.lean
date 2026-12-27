import Results.OperatorGraphMeasure
import Results.OperatorGraphPolynomial

noncomputable section
namespace PolarVolumes.PolyCore
open Area MeasureTheory Set Filter Transverse Gap Linearization.Model
open scoped Topology ContDiff RealInnerProductSpace Matrix
variable {K : Set Plane} {φ φ₀ : Plane → ℝ} {p p₀ : Plane → Plane} {t : ℝ}
variable (P : Sublevel.AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)

def piola (φ : Plane → ℝ) (p : Plane → Plane) (G : VF) : VF :=
  fun i x => if i = 0 then Hess φ x 1 1 * G 0 (p x) - Hess φ x 0 1 * G 1 (p x)
    else Hess φ x 0 0 * G 1 (p x) - Hess φ x 0 1 * G 0 (p x)

include P hφ in
theorem piola_smooth {G : VF} (hg : Smooth G) : Smooth (piola φ p G) := by
  have hs (i j : I) : ContDiff ℝ ∞ (fun x => Hess φ x i j) := D_inf (D_inf hφ i) j
  have gc (i : I) := (hg i).comp (grad_smooth P hφ)
  intro i
  fin_cases i
  · exact ((hs 1 1).mul (gc 0)).sub ((hs 0 1).mul (gc 1))
  · exact ((hs 0 0).mul (gc 1)).sub ((hs 0 1).mul (gc 0))

include P hφ in
theorem piola_div {G : VF} (hg : Smooth G) (x : Plane) :
    Gap.div (piola φ p G) x = density (mix φ φ₀ t 0) x * Gap.div G (p x) := by
  have gd (i : I) := (hg i).differentiable (by simp)
  have gc (i : I) : Differentiable ℝ (fun y => G i (p y)) := (gd i).comp P.smooth
  have d (i j l a b c u : I) :
      D u (fun y => Hess φ y i j * G l (p y) - Hess φ y a b * G c (p y)) x =
      D u (D j (D i φ)) x * G l (p x) + Hess φ x i j * D u (G l ∘ p) x -
      (D u (D b (D a φ)) x * G c (p x) + Hess φ x a b * D u (G c ∘ p) x) := by
    rw [d_sub (diff_mul (hess_diff hφ _ _) (gc _)) (diff_mul (hess_diff hφ _ _) (gc _)),
      d_mul (hess_diff hφ _ _) (gc _),d_mul (hess_diff hφ _ _) (gc _)]
    rfl
  have h : D 0 (D 1 (D 1 φ)) x = D 1 (D 1 (D 0 φ)) x := by
    rw [commute (D_inf hφ 1) x 0 1,
      show D 0 (D 1 φ) = D 1 (D 0 φ) from funext fun y => commute hφ y _ _]
  have hc : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
  change D 0 (fun y => Hess φ y 1 1 * G 0 (p y) - Hess φ y 0 1 * G 1 (p y)) x +
    D 1 (fun y => Hess φ y 0 0 * G 1 (p y) - Hess φ y 0 1 * G 0 (p y)) x = _
  rw [d,d,h,commute (D_inf hφ 0) x 1 0,← path_det P hφ,determinant,Gap.div]
  simp only [chain_rule P hφ x (gd 0 _),chain_rule P hφ x (gd 1 _),hc]
  ring

include P hφ in
theorem piola_identify {G H : VF}
    (h : ∀ x, val G (p x) = hm φ x *ᵥ val H (p x)) (i : I) (x : Plane) :
    piola φ p G i x = density (mix φ φ₀ t 0) x * H i (p x) := by
  have he (j : I) : G j (p x) = ∑ k, Hess φ x j k * H k (p x) := congrFun (h x) j
  have hc : Hess φ x 1 0 = Hess φ x 0 1 := commute hφ x 0 1
  rw [← path_det P hφ]
  fin_cases i <;> simp [piola,he,Fin.sum_univ_two,determinant,hc] <;> ring

include P hφ in
theorem piola_integral {G H : VF} (hg : Smooth G)
    (hh : ∀ i, ContinuousOn (H i) K)
    (h : ∀ x, val G (p x) = hm φ x *ᵥ val H (p x)) :
    (∫ y in K, Gap.div G y) = 0 := by
  have hi (i : I) : Integrable (piola φ p G i) := by
    rw [show piola φ p G i = fun x => density (mix φ φ₀ t 0) x * H i (p x) from
      funext (piola_identify P hφ h i)]
    exact (path_integrable P hφ (H i)).mp ((hh i).integrableOn_compact P.compact)
  have hc : Continuous (Gap.div G) :=
    (D_inf (hg 0) 0).continuous.add (D_inf (hg 1) 1).continuous
  have hd := (path_integrable P hφ (Gap.div G)).mp (hc.continuousOn.integrableOn_compact P.compact)
  have he : Gap.div (piola φ p G) = fun x => density (mix φ φ₀ t 0) x * Gap.div G (p x) :=
    funext (piola_div P hφ hg)
  rw [path_integral P hφ,← he]
  rw [← he] at hd
  exact integrated_div (piola_smooth P hφ hg) hi hd

#print axioms piola_smooth
#print axioms piola_div
#print axioms piola_identify
#print axioms piola_integral
end PolarVolumes.PolyCore