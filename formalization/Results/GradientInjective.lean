import Results.Transverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace PolarVolumes.Transverse
open Area ConeHessian ReebSlice
variable {φ : Plane → ℝ} {q : Plane → Plane} {H : Plane → Mat}
    (c : SecondOrder φ q H)
    (hp : ∀ s, ∀ a : Plane, a ≠ 0 → 0 < dot (step (H s) a) a)
include c

lemma direct_pair (z : Plane) (h x : Space) :
    direct (cone z φ) h x = pairing h (gradient (cone z φ) x) := by
  rw [gradient_eq c,cone_direct c]
  simp [ConeHessian.slope,transverse,pairing,lift,dot]
  ring

lemma pairing_direction (z : Plane) (x : Space) :
    pairing (Comparison.direction z) (gradient (cone z φ) x) = cone z φ x := by
  rw [gradient_eq c,dir_pair]
  simp [lift,dot]
  ring

include hp
theorem gradient_injective (z : Plane) : Function.Injective (gradient (cone z φ)) := by
  intro x y hxy
  by_contra hne
  let h := y - x
  have hh : h ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let g : ℝ → ℝ := fun t => direct (cone z φ) h (x + t • h)
  have hs : StrictMono g := by
    apply strictMono_of_deriv_pos
    intro t
    have e : (fun u : ℝ => direct (cone z φ) h (x + t • h + u • h)) =
        (fun u : ℝ => g (t+u)) := by
      funext u
      simp [g,add_smul,add_assoc]
    have dp := positive_mixed c hp z h (x + t • h) hh
    unfold direct at dp
    change 0 < deriv (fun u : ℝ => direct (cone z φ) h (x + t • h + u • h)) 0 at dp
    rw [e,deriv_comp_const_add,add_zero] at dp
    exact dp
  have he : g 0 = g 1 := by
    simp [g,h,direct_pair c,hxy]
  exact zero_ne_one (hs.injective he)

#print axioms gradient_injective
#print axioms pairing_direction
end PolarVolumes.Transverse
