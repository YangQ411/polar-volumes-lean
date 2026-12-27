import Results.WeakExclusionPerturb

noncomputable section
namespace PolarVolumes.Gap
open Area Filter Topology MeasureTheory Set Transverse Sublevel
open scoped ContDiff
variable {φ φ₀ u : Plane → ℝ} {K : Set Plane} {p p₀ : Plane → Plane} {t : ℝ}
variable {B F : Plane → Matrix I I ℝ} {σ : Plane → ℝ}


def divRow (F : Plane → Matrix I I ℝ) (y : Plane) (j : I) :=
  ∑ i, D i (fun q => F q i j) y

def drift (F B : Plane → Matrix I I ℝ) (y : Plane) (i : I) :=
  divRow (fun q => F q * B q) y i + ∑ k, ∑ l, B y k l * D i (fun q => F q l k) y

lemma local_mul_D {f g : Plane → ℝ} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : I) :
    D i (fun z => f z * g z) x = D i f x * g x + f x * D i g x := by
  rw [D,fderiv_fun_mul hf hg]
  simp [D]
  ring

lemma local_add_D {f g : Plane → ℝ} {x : Plane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : I) :
    D i (fun z => f z + g z) x = D i f x + D i g x := by
  rw [D,fderiv_fun_add hf hg]
  rfl

lemma product_smooth {y : Plane}
    (sF : ∀ i j, ContDiffAt ℝ ∞ (fun q => F q i j) y)
    (sB : ∀ i j, ContDiffAt ℝ ∞ (fun q => B q i j) y) (i j : I) :
    ContDiffAt ℝ ∞ (fun q => (F q * B q) i j) y := by
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((sF i 0).mul (sB 0 j)).add ((sF i 1).mul (sB 1 j))

lemma entry_chain (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hF : ∀ x, F (p x) = hm φ x) (x : Plane)
    (sF : ∀ i j, ContDiffAt ℝ ∞ (fun q => F q i j) (p x)) (l j k : I) :
    D k (fun z => Hess φ z l j) x =
      F (p x) 0 k * D 0 (fun q => F q l j) (p x) +
      F (p x) 1 k * D 1 (fun q => F q l j) (p x) := by
  have e : (fun z => Hess φ z l j) = (fun q => F q l j) ∘ p := by
    funext z
    rw [Function.comp_apply,hF]
    rfl
  rw [e,chain_rule P hφ x ((sF l j).differentiableAt (by simp))]
  simp [hF,hm,mul_comm]

set_option maxHeartbeats 1200000 in
theorem divRow_sandwich (P : AtTime K φ φ₀ p p₀ t) (hφ : ContDiff ℝ ∞ φ)
    (hF : ∀ x, F (p x) = hm φ x) (x : Plane)
    (sF : ∀ i j, ContDiffAt ℝ ∞ (fun q => F q i j) (p x))
    (sB : ∀ i j, ContDiffAt ℝ ∞ (fun q => B q i j) (p x)) (j : I) :
    divRow (fun q => F q * B q * F q) (p x) j =
    ∑ i, drift F B (p x) i * F (p x) i j := by
  have sy (k l : I) :
      F (p x) 0 k * D 0 (fun q => F q l j) (p x) +
      F (p x) 1 k * D 1 (fun q => F q l j) (p x) =
      F (p x) 0 j * D 0 (fun q => F q l k) (p x) +
      F (p x) 1 j * D 1 (fun q => F q l k) (p x) := by
    rw [← entry_chain P hφ hF x sF,← entry_chain P hφ hF x sF]
    exact commute (D_inf hφ l) x k j
  let R := fun q => F q * B q
  have dr (i j) : DifferentiableAt ℝ (fun q => R q i j) (p x) :=
    (product_smooth sF sB i j).differentiableAt (by simp)
  have df (i j) := (sF i j).differentiableAt (by simp)
  have der (i : I) : D i (fun q => (F q * B q * F q) i j) (p x) =
      D i (fun q => R q i 0) (p x) * F (p x) 0 j + R (p x) i 0 * D i (fun q => F q 0 j) (p x) +
      (D i (fun q => R q i 1) (p x) * F (p x) 1 j + R (p x) i 1 * D i (fun q => F q 1 j) (p x)) := by
    change D i (fun q => (R q * F q) i j) (p x) = _
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    have d₀ : DifferentiableAt ℝ (fun q => R q i 0 * F q 0 j) (p x) := (dr i 0).mul (df 0 j)
    have d₁ : DifferentiableAt ℝ (fun q => R q i 1 * F q 1 j) (p x) := (dr i 1).mul (df 1 j)
    rw [local_add_D d₀ d₁,
        local_mul_D (dr i 0) (df 0 j),local_mul_D (dr i 1) (df 1 j)]
  simp only [drift,divRow,Fin.sum_univ_two,der]
  simp only [R,Matrix.mul_apply,Fin.sum_univ_two]
  linear_combination B (p x) 0 0 * sy 0 0 + B (p x) 0 1 * sy 0 1 +
    B (p x) 1 0 * sy 1 0 + B (p x) 1 1 * sy 1 1

#print axioms entry_chain
#print axioms divRow_sandwich
end PolarVolumes.Gap
