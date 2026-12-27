import Results.TraceJet
noncomputable section
namespace PolarVolumes.RealTrace
open Area Gap Filter Topology
open scoped ContDiff

variable {x : Plane} {i : I} {f g : Plane → ℝ} {a b c d e w : ℝ}

def entry (f : Plane → ℝ) (i j : I) : Plane → ℝ := fun y => Hess f y i j
def cubic (f : Plane → ℝ) (x : Plane) (k i j : I) := D k (entry f i j) x
def fourth (f : Plane → ℝ) (x : Plane) (k i : I) := D k (D k (entry f i i)) x

lemma entry_smooth (hf : ContDiff ℝ ∞ f) (i j : I) :
    ContDiff ℝ ∞ (entry f i j) := D_inf (D_inf hf i) j

lemma cubic_symm (hf : ContDiff ℝ ∞ f) (x : Plane) (k i j : I) :
    cubic f x k i j = cubic f x k j i := by
  have h : entry f i j = entry f j i := funext fun y => commute hf y j i
  rw [cubic,cubic,h]

lemma cubic_swap (hf : ContDiff ℝ ∞ f) (x : Plane) (k i j : I) :
    cubic f x k i j = cubic f x j i k := commute (D_inf hf i) x k j

lemma fourth_swap (hf : ContDiff ℝ ∞ f) (x : Plane) (k i : I) :
    fourth f x k i = fourth f x i k := by
  have h (a b : I) : D a (entry f b b) = D b (entry f b a) :=
    funext fun y => commute (D_inf hf b) y a b
  have e : entry f i k = entry f k i := funext fun y => commute hf y k i
  rw [fourth,fourth,h k i,h i k,e,commute (entry_smooth hf k i) x k i]

structure Normal (f : Plane → ℝ) (x : Plane) (p q : ℝ) : Prop where
  fst : entry f 0 0 x = p
  mix : entry f 0 1 x = 0
  snd : entry f 1 1 x = q

variable {p q : ℝ}

lemma det_jet (hf : ContDiff ℝ ∞ f) (h : Normal f x 1 1) (k : I) :
    let a := cubic f x k 0 0
    let b := cubic f x k 0 1
    let c := cubic f x k 1 1
    Jet x k (determinant f) 1 (a + c)
      (fourth f x k 0 + fourth f x k 1 + 2*a*c - 2*b^2) := by
  have u := jet_self (entry_smooth hf 0 0) x k
  have v := jet_self (entry_smooth hf 0 1) x k
  have w := jet_self (entry_smooth hf 1 1) x k
  rw [h.fst] at u
  rw [h.mix] at v
  rw [h.snd] at w
  have r := (u.mul w).sub (v.mul v)
  unfold determinant
  simp only [sq]
  convert r using 1 <;> first | rfl | (simp only [fourth,cubic]; ring) | ring

lemma log_det_jet (hf : ContDiff ℝ ∞ f) (h : Normal f x 1 1) (k : I) :
    Hess (fun y => Real.log (determinant f y)) x k k =
      fourth f x k 0 + fourth f x k 1 - (cubic f x k 0 0)^2 -
      2*(cubic f x k 0 1)^2 - (cubic f x k 1 1)^2 := by
  rw [(det_jet hf h k).log_second one_ne_zero]
  ring

lemma trace_jet (hf : ContDiff ℝ ∞ f) (hp : Positive f) (hg : ContDiff ℝ ∞ g)
    (h : Normal f x 1 1) (d : Normal g x p q) (k : I) :
    let a := cubic f x k 0 0
    let b := cubic f x k 0 1
    let c := cubic f x k 1 1
    let u := cubic g x k 0 0
    let v := cubic g x k 0 1
    let w := cubic g x k 1 1
    Jet x k (lap f g) (p+q) (u+w-p*a-q*c)
      (fourth g x k 0 + fourth g x k 1 - p*fourth f x k 0 - q*fourth f x k 1 +
        2*(p*(a^2+b^2)+q*(b^2+c^2)) - 2*(a*u+2*b*v+c*w)) := by
  have r (j l : I) := jet_self (entry_smooth hf j l) x k
  have s (j l : I) := jet_self (entry_smooth hg j l) x k
  have n := (((r 1 1).mul (s 0 0)).add ((r 0 0).mul (s 1 1))).sub
    (((r 0 1).scale 2).mul (s 0 1))
  rw [h.fst,h.mix,h.snd,d.fst,d.mix,d.snd] at n
  have m := n.quotient (det_jet hf h k) (fun y => (positive_det hf hp y).2.ne')
  convert m using 1 <;> first | rfl | (simp only [fourth,cubic]; ring) | ring

#print axioms trace_jet
#print axioms log_det_jet
end PolarVolumes.RealTrace
