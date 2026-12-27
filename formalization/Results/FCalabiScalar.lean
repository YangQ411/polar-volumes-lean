import Results.FCalabiBounds
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}

theorem scalar_max (C d L S T B R a k : ℝ)
    (hc : 0 < C) (hd : 0 ≤ d) (hk : k = C * (C + d + 1))
    (hs : 0 ≤ S) (ht : S ≤ C * T) (hb : |B| ≤ C * (1 + S))
    (hr : |R| ≤ d) (ha : a ∈ Icc (0:ℝ) 1)
    (hm : a * a * B + R * S + k * (-L + T) ≤ 0) :
    S ≤ C + k * L := by
  have h : -C * (1 + S) ≤ a * a * B := by
    have h1 : a * a ≤ 1 := by nlinarith [ha.1,ha.2]
    nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (mul_self_nonneg a),
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ C * (1 + S) by positivity)]
  have h2 := mul_le_mul_of_nonneg_right (abs_le.mp hr).1 hs
  have h3 := mul_le_mul_of_nonneg_left ht (show 0 ≤ C + d + 1 by positivity)
  rw [hk] at hm ⊢
  linarith only [h,h2,h3,hm]

theorem scalar_near (C d L S a k v X : ℝ)
    (hc : 0 < C) (hd : 0 ≤ d) (hl : 0 ≤ L) (hk : k = C * (C + d + 1))
    (hs : 0 ≤ S) (ha : 1/2 < a) (hv : |v| ≤ L)
    (hm : a * a * S + k * v ≤ C + 2*k*L)
    (hx : X^2 ≤ C * S) :
    X ≤ C * (4 * (C + 3*k*L)) + 1 := by
  have hkp : 0 ≤ k := by rw [hk]; positivity
  have h : 1/4 ≤ a * a := by nlinarith
  have h1 : S ≤ 4 * (C + 3*k*L) := by
    linarith only [mul_le_mul_of_nonneg_right h hs, mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hkp,hm]
  nlinarith only [hx,mul_le_mul_of_nonneg_left h1 hc.le,sq_nonneg (X-1),sq_nonneg X]

end PolarVolumes.LocalLift.Calabi
