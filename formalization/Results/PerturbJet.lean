import Results.DistributionPoisson
noncomputable section
namespace PolarVolumes.Schauder.Newton
open Set Filter MeasureTheory
open scoped Topology
set_option synthInstance.maxSize 7000
set_option maxHeartbeats 1800000
variable {α M : ℝ}

lemma lower_bound {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X → F}
    (hα : 0 < α) (hl : α < 1) (hm : 0 ≤ M)
    (hd : Differentiable ℝ g) (hu : ∀ x, ‖g x‖ ≤ M)
    (hh : ∀ x, ‖fderiv ℝ g x‖ ≤ M) (x y : X) :
    ‖g x - g y‖ ≤ 2*M*dist x y ^ α := by
  rcases le_total (dist x y) 1 with he|he
  · have h : dist x y ≤ dist x y ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg he hα.le hl.le
    have e := (convex_univ (𝕜:=ℝ) (E:=X)).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hd x) (fun x _ => hh x) (mem_univ y) (mem_univ x)
    rw [← dist_eq_norm x y] at e
    exact e.trans (mul_le_mul (by linarith) h dist_nonneg (by positivity))
  · have e := (norm_sub_le _ _).trans (add_le_add (hu x) (hu y))
    exact e.trans (by nlinarith [Real.one_le_rpow he hα.le])

abbrev FullJet := ℝ × Grad E × Hess E
def entries (g : E → ℝ) (x : E) : FullJet :=
  (g x,fderiv ℝ g x,fderiv ℝ (fderiv ℝ g) x)
abbrev Coeff := E → FullJet →L[ℝ] ℝ

def Small {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : E → V →L[ℝ] ℝ) (α ε : ℝ) :=
  (∀ x, ‖A x‖ ≤ ε) ∧ (∀ x y, ‖A x-A y‖ ≤ ε * dist x y ^ α) ∧
    (∀ x, 1/4 < ‖x‖ → A x = 0)

theorem entries_bound {g : E → ℝ} (hα : 0 < α) (hl : α < 1) (hm : 0 ≤ M)
    (hg : Jet univ α M g) :
    (∀ x, ‖entries g x‖ ≤ M) ∧
    ∀ x y, ‖entries g x - entries g y‖ ≤ 2*M*dist x y ^ α := by
  have a (x : E) := hg.1 x trivial
  have b (x : E) : ‖g x‖ ≤ M := (a x).2.2.1
  have c (x : E) := (a x).2.2.2.1
  have d (x : E) := (a x).2.2.2.2
  constructor
  · exact fun x => max_le (b x) (max_le (c x) (d x))
  intro x y
  exact max_le (lower_bound hα hl hm (fun z => (a z).1) b c x y)
    (max_le (lower_bound hα hl hm (fun z => (a z).2.1) c d x y)
      ((hg.2 x trivial y trivial).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))

theorem small_apply {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : E → V}
    (hm : 0 ≤ M) (b : ∀ x, ‖u x‖ ≤ M)
    (c : ∀ x y, ‖u x - u y‖ ≤ 2*M*dist x y ^ α)
    {A : E → V →L[ℝ] ℝ} {ε : ℝ} (he : 0 ≤ ε) (ha : Small A α ε) :
    Bound univ α (3*ε*M) (fun x => A x (u x)) := by
  constructor
  · intro x _
    exact ((A x).le_opNorm _).trans ((mul_le_mul (ha.1 x) (b x)
      (norm_nonneg _) he).trans (by nlinarith [mul_nonneg he hm]))
  intro x _ y _
  rw [show A x (u x) - A y (u y) =
    A x (u x-u y) + (A x-A y) (u y) by
      rw [map_sub,ContinuousLinearMap.sub_apply]; ring,← Real.norm_eq_abs]
  apply (norm_add_le _ _).trans
  have h1 := ((A x).le_opNorm _).trans (mul_le_mul (ha.1 x) (c x y) (norm_nonneg _) he)
  have h2 := ((A x - A y).le_opNorm _).trans (mul_le_mul (ha.2.1 x y) (b y)
    (norm_nonneg _) (by positivity))
  exact (add_le_add h1 h2).trans (le_of_eq (by ring))

#print axioms small_apply
end PolarVolumes.Schauder.Newton
