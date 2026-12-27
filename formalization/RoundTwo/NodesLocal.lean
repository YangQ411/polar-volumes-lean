import RoundTwo.CyclicDegree
import Mathlib.Tactic.FieldSimp

/-! # Finite nodes via exact transverse factors

On each plane Z = constant the two lines become coordinate functions.
In the derivative in the u-direction the critical form has a factor v.
Removing this factor reduces the initial-form calculation to first jets.
-/

noncomputable section
namespace RoundTwo.Nodes

open MvPolynomial Cyclic

local notation "S" => MvPolynomial (Fin 3) ℚ

/-- The direction with derivative 1 on the first line and 0 on the second. -/
def along (a b : ℚ × ℚ) : ℚ × ℚ :=
  (-b.2 / det a b, b.1 / det a b)

def deriv (d : ℚ × ℚ) (p : S) : S := C d.1 * pderiv 0 p + C d.2 * pderiv 1 p

theorem deriv_mul (d : ℚ × ℚ) (p q : S) :
    deriv d (p*q) = deriv d p * q + p * deriv d q := by
  simp only [deriv, pderiv_mul]
  ring

theorem deriv_sub (d : ℚ × ℚ) (p q : S) :
    deriv d (p-q) = deriv d p - deriv d q := by
  simp only [deriv, map_sub]
  ring

theorem deriv_add (d : ℚ × ℚ) (p q : S) :
    deriv d (p+q) = deriv d p + deriv d q := by
  simp only [deriv, map_add]
  ring

theorem deriv_line (d a : ℚ × ℚ) :
    deriv d (L a) = C (-(d.1 * a.1 + d.2 * a.2)) := by
  simp [deriv, L, pderiv_X, add_comm]

theorem along_left {a b : ℚ × ℚ} (hd : det a b ≠ 0) :
    deriv (along a b) (L a) = 1 := by
  rw [deriv_line, ← map_one (C (σ := Fin 3) (R := ℚ))]
  apply congrArg C
  simp only [along]
  field_simp
  unfold det
  ring

theorem along_right (a b : ℚ × ℚ) : deriv (along a b) (L b) = 0 := by
  rw [deriv_line, ← map_zero (C (σ := Fin 3) (R := ℚ))]
  apply congrArg C
  simp only [along, div_eq_mul_inv]
  ring

theorem det_flip {a b : ℚ × ℚ} (hd : det a b ≠ 0) : det b a ≠ 0 := by
  rw [show det b a = -det a b by unfold det; ring]
  exact neg_ne_zero.mpr hd

def critical (d : ℚ × ℚ) (D N : S) : S := D * deriv d N - N * deriv d D

def transverse (d : ℚ × ℚ) (u N W : S) : S :=
  u * W * deriv d N - N * (W + u * deriv d W)

variable {d e : ℚ × ℚ} {u v W N H D : S} {x : Fin 3 → ℚ}

theorem factor (hu : deriv d u = 1) (hv : deriv d v = 0) (hD : D = u*v*W) :
    critical d D N = v * transverse d u N W := by
  simp only [critical, transverse, hD, deriv_mul, hu, hv]
  ring

theorem transverse_value (hu : eval x u = 0) :
    eval x (transverse d u N W) = -(eval x N * eval x W) := by
  simp [transverse, hu]

/-- In the zero-constant case the u-derivative cancels, leaving only the
v-derivative. Thus the critical form has pure quadratic initial term. -/
theorem transverse_linear (hu : eval x u = 0) (hn : eval x N = 0)
    (hd : deriv d u = 1) (he : deriv e u = 0) :
    eval x (deriv d (transverse d u N W)) = 0 ∧
    eval x (deriv e (transverse d u N W)) = -(eval x (deriv e N) * eval x W) := by
  simp only [transverse, deriv_sub, deriv_add, deriv_mul, map_sub, map_mul,
    map_add, hu, hn, hd, he, map_one, map_zero]
  constructor <;> ring

theorem transformed_dvd
    (hX : H ∣ D * pderiv 0 N - N * pderiv 0 D)
    (hY : H ∣ D * pderiv 1 N - N * pderiv 1 D) (d : ℚ × ℚ) :
    H ∣ critical d D N := by
  convert dvd_add (dvd_mul_of_dvd_right hX (C d.1)) (dvd_mul_of_dvd_right hY (C d.2)) using 1
  unfold critical deriv
  ring

/-- A simple zero transverse to a line rules out divisibility by that line. -/
theorem not_dvd_of_deriv {A : S} (hu : eval x u = 0) (hd : deriv d u = 0)
    (ha : eval x (deriv d A) ≠ 0) : ¬u ∣ A := by
  rintro ⟨q,rfl⟩
  simp [deriv_mul, hu, hd] at ha

theorem cancel_prime {A : S} (hp : Prime u) (hh : ¬u ∣ H) (hd : H ∣ u*A) : H ∣ A := by
  obtain ⟨q,hq⟩ := hd
  obtain ⟨r,rfl⟩ := (hp.dvd_or_dvd (show u ∣ H*q from hq ▸ dvd_mul_right u A)).resolve_left hh
  exact ⟨r, mul_left_cancel₀ hp.ne_zero (hq.trans (mul_left_comm H u r))⟩

/-- If a product has nonzero derivative at a zero of H, its cofactor is
nonvanishing and H has nonzero derivative. -/
theorem simple_product {A : S} (hH : eval x H = 0)
    (hA : eval x (deriv d (H*A)) ≠ 0) :
    eval x (deriv d H) ≠ 0 ∧ eval x A ≠ 0 := by
  simpa [deriv_mul, hH, mul_ne_zero_iff] using hA

theorem independent {A B : S} (ha : H ∣ A) (hb : H ∣ B)
    (had : eval x (deriv d A) ≠ 0) (hbd : eval x (deriv d B) = 0)
    (hbe : eval x (deriv e B) ≠ 0) : eval x H ≠ 0 := by
  intro hH
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  have h := mul_ne_zero (simple_product hH had).1 (simple_product hH hbe).2
  apply h
  simpa [deriv_mul, hH] using hbd

/-- Cancel the two coordinate factors against a putative common divisor.
Primality is used only for cancellation in the polynomial ring. -/
theorem strip {A B : S} (hu : Prime u) (hv : Prime v)
    (huv : ¬u ∣ v) (hvu : ¬v ∣ u)
    (hua : ¬u ∣ A) (hvb : ¬v ∣ B)
    (ha : H ∣ v*A) (hb : H ∣ u*B) : H ∣ A ∧ H ∣ B := by
  have hn : ¬u ∣ H := fun h => hua ((hu.dvd_or_dvd (h.trans ha)).resolve_left huv)
  have hm : ¬v ∣ H := fun h => hvb ((hv.dvd_or_dvd (h.trans hb)).resolve_left hvu)
  exact ⟨cancel_prime hv hm ha, cancel_prime hu hn hb⟩

theorem coord_not_dvd (hu : eval x u = 0) (he : deriv e u = 0)
    (hv : deriv e v = 1) : ¬u ∣ v :=
  not_dvd_of_deriv hu he (by rw [hv, map_one]; exact one_ne_zero)

theorem not_dvd_of_value {A : S} (hu : eval x u = 0)
    (ha : eval x A ≠ 0) (h : u ∣ A) : False := by
  obtain ⟨q,rfl⟩ := h
  simp [hu] at ha

/-- The adjacent case has a nonzero constant numerator. Otherwise the two
directional derivatives of the numerator at the crossing are nonzero. -/
theorem local_ne (pu : Prime u) (pv : Prime v)
    (hu : eval x u = 0) (hv : eval x v = 0)
    (du : deriv d u = 1) (dv : deriv d v = 0)
    (eu : deriv e u = 0) (ev : deriv e v = 1)
    (hD : D = u*v*W) (hw : eval x W ≠ 0)
    (hn : eval x N = 0 → eval x (deriv d N) ≠ 0 ∧ eval x (deriv e N) ≠ 0)
    (ha : H ∣ critical d D N) (hb : H ∣ critical e D N) : eval x H ≠ 0 := by
  rw [factor du dv hD] at ha
  rw [factor ev eu (hD.trans (by rw [mul_comm u v] : u*v*W = v*u*W))] at hb
  have hs := strip pu pv (coord_not_dvd hu eu ev) (coord_not_dvd hv dv du)
    (H := H) (A := transverse d u N W) (B := transverse e v N W)
  by_cases h : eval x N = 0
  · have ha' := transverse_linear (W := W) hu h du eu
    have hb' := transverse_linear (W := W) hv h ev dv
    have he : eval x (deriv e (transverse d u N W)) ≠ 0 := by
      rw [ha'.2]
      exact neg_ne_zero.mpr (mul_ne_zero (hn h).2 hw)
    have hd : eval x (deriv d (transverse e v N W)) ≠ 0 := by
      rw [hb'.2]
      exact neg_ne_zero.mpr (mul_ne_zero (hn h).1 hw)
    obtain ⟨h₁,h₂⟩ := hs (not_dvd_of_deriv hu eu he) (not_dvd_of_deriv hv dv hd) ha hb
    exact independent h₁ h₂ he hb'.1 hd
  · have ha' : eval x (transverse d u N W) ≠ 0 := by
      rw [transverse_value hu]
      exact neg_ne_zero.mpr (mul_ne_zero h hw)
    have hb' : eval x (transverse e v N W) ≠ 0 := by
      rw [transverse_value hv]
      exact neg_ne_zero.mpr (mul_ne_zero h hw)
    obtain ⟨h₁,_⟩ := hs (not_dvd_of_value hu ha') (not_dvd_of_value hv hb') ha hb
    exact fun hH => not_dvd_of_value hH ha' h₁

end RoundTwo.Nodes
