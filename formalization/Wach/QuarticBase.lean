import Wach.Core
import Mathlib.Tactic.LinearCombination

/-! Elimination of a pair linear and quadratic in t on the H chart. -/
noncomputable section
namespace Wach.Quartic
set_option maxHeartbeats 1000000

structure Pair (K : Type*) where
  p₂ : K
  p₁ : K
  p₀ : K
  r₁ : K
  r₀ : K
  u : K
  v₁ : K
  v₀ : K
  w₁ : K
  w₀ : K

structure Coeff (K : Type*) where
  A : K
  B : K
  C : K
  D : K
  E : K

variable {K : Type*} [CommRing K]

namespace Coeff
variable (L : Coeff K)

def value (s : K) := L.A*s^4 + L.B*s^3 + L.C*s^2 + L.D*s + L.E
def slope (s : K) := 4*L.A*s^3 + 3*L.B*s^2 + 2*L.C*s + L.D

/-- 27 times the discriminant, written via binary quartic invariants. -/
def disc :=
  4*(12*L.A*L.E - 3*L.B*L.D + L.C^2)^3 -
   (72*L.A*L.C*L.E + 9*L.B*L.C*L.D - 27*L.A*L.D^2 - 27*L.B^2*L.E - 2*L.C^3)^2

theorem simple (hd : L.disc ≠ 0) (s : K) (h : L.value s = 0) : L.slope s ≠ 0 := by
  intro hs
  apply hd
  have d : L.D = -(4*L.A*s^3+3*L.B*s^2+2*L.C*s) := by
    unfold slope at hs
    linear_combination hs
  have e : L.E = -(L.A*s^4+L.B*s^3+L.C*s^2+L.D*s) := by
    unfold value at h
    linear_combination h
  rw [disc,e,d]
  ring

end Coeff

namespace Pair
variable (L : Pair K)

def P (s : K) := L.p₂*s^2 + L.p₁*s + L.p₀
def R (s : K) := L.r₁*s + L.r₀
def V (s : K) := L.v₁*s + L.v₀
def W (s : K) := L.w₁*s + L.w₀
def f (s t : K) := L.P s - L.R s*t
def g (s t : K) := L.u*t^2 + L.V s*t + L.W s

def Q : Coeff K where
  A := L.u*L.p₂^2 + L.v₁*L.p₂*L.r₁
  B := 2*L.u*L.p₂*L.p₁ + L.v₁*(L.p₂*L.r₀+L.p₁*L.r₁) + L.v₀*L.p₂*L.r₁ + L.w₁*L.r₁^2
  C := L.u*(L.p₁^2+2*L.p₂*L.p₀) + L.v₁*(L.p₁*L.r₀+L.p₀*L.r₁) +
    L.v₀*(L.p₂*L.r₀+L.p₁*L.r₁) + 2*L.w₁*L.r₁*L.r₀ + L.w₀*L.r₁^2
  D := 2*L.u*L.p₁*L.p₀ + L.v₁*L.p₀*L.r₀ + L.v₀*(L.p₁*L.r₀+L.p₀*L.r₁) +
    L.w₁*L.r₀^2 + 2*L.w₀*L.r₁*L.r₀
  E := L.u*L.p₀^2 + L.v₀*L.p₀*L.r₀ + L.w₀*L.r₀^2

theorem eval (s : K) :
    L.Q.value s = L.u*(L.P s)^2 + L.V s*L.P s*L.R s + L.W s*(L.R s)^2 := by
  simp only [Coeff.value,Q,P,V,R,W]
  ring

theorem deriv (s : K) :
    L.Q.slope s =
      2*L.u*L.P s*(2*L.p₂*s+L.p₁) + L.v₁*L.P s*L.R s + L.V s*(2*L.p₂*s+L.p₁)*L.R s +
      L.V s*L.P s*L.r₁ + L.w₁*(L.R s)^2 + 2*L.W s*L.R s*L.r₁ := by
  simp only [Coeff.slope,Q,P,V,R,W]
  ring

def J (s t : K) := (2*L.p₂*s + L.p₁ - L.r₁*t)*(2*L.u*t + L.V s) + L.R s*(L.v₁*t + L.w₁)

theorem reduced (s t : K) (hf : L.f s t = 0) :
    L.Q.value s = (L.R s)^2 * L.g s t := by
  rw [L.eval,sub_eq_zero.mp hf,g]
  ring

theorem determinant (s t : K) (hf : L.f s t = 0) (hg : L.g s t = 0) :
    L.Q.slope s = L.R s * L.J s t := by
  rw [L.deriv,sub_eq_zero.mp hf,J]
  unfold g at hg
  linear_combination 2 * L.r₁ * L.R s * hg

end Pair
end Wach.Quartic
