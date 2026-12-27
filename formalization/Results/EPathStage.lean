import Results.DInverseCases
import Results.EPathEquation
noncomputable section
namespace PolarVolumes.LocalLift
open Area Transverse Set Lifted Filter MeasureTheory Input Linearization Sobolev
open Linearization.Model PolyCore Sublevel
open PentagonToric (Vec)
open scoped Topology ContDiff RealInnerProductSpace Matrix
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 480000

namespace Continuation
/-- Path I and the second path are separate even at the shared junction. -/
inductive Route where
  | first
  | second

def slope : Route → ℝ
  | .first => 0
  | .second => 3

def allowed : Route → Set ℝ
  | .first => Icc 0 1
  | .second => Ico 0 1

def onPath (j : Route) (f f₀ : Plane → ℝ) (p p₀ : Plane → Plane) (t c : ℝ) : Prop :=
  match j with
  | .first => First f₀ p p₀ t c
  | .second => Equation f f₀ p p₀ t c

def parameter (j : Route) (f f₀ : Plane → ℝ) (p₀ : Plane → Plane) (x : Plane) : ℝ :=
  match j with
  | .first => -ricci f₀ p₀ x
  | .second => 3*(f x - f₀ x)

variable {K : Set Plane} {f f₀ : Plane → ℝ} {p p₀ p' : Plane → Plane} {t c : ℝ}

theorem inverse_stage (j : Route)
    (hr : ContDiff ℝ ∞ f₀) (ht : t ∈ allowed j)
    (he : onPath j f f₀ p p₀ t c) :
    InverseStage f f₀ p p₀ (slope j * t) := by
  cases j with
  | first =>
    rw [slope,zero_mul]
    exact InverseStage.first ht he
  | second =>
    change t ∈ Ico (0:ℝ) 1 at ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      rw [mul_zero]
      have h1 : First f₀ p p₀ 1 c := by
        intro x
        change Equation f f₀ p p₀ 0 c at he
        simpa [ricci] using he x
      exact InverseStage.first (by constructor <;> norm_num) h1
    · exact Or.inr ⟨hr,t,⟨h,ht.2⟩,rfl,c,he⟩

theorem residual_iff (j : Route) (B : Primal K f₀ p₀) (A : Primal K f p)
    (he : onPath j f f₀ p p₀ t c) (hp : ∀ x, 0 < jacobian p' x)
    (v : Plane → ℝ) (ε d : ℝ) :
    onPath j (fun x => f x + v x) f₀ p' p₀ (t+ε) (c+d) ↔
      ∀ x, Real.log (jacobian p' x / jacobian p x) +
        (slope j * t + slope j * ε) * v x + ε * parameter j f f₀ p₀ x - d = 0 := by
  cases j with
  | first =>
    rw [onPath,first_increment B A he hp]
    simp [slope,parameter,sub_eq_add_neg]
  | second =>
    rw [onPath,second_increment B A he hp]
    apply forall_congr'
    intro x
    simp only [slope,parameter]
    ring_nf

#print axioms inverse_stage
#print axioms residual_iff
end Continuation
end PolarVolumes.LocalLift
