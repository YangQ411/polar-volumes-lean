import Results.FLimitWirt
import Results.FLimitDirectional
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped ComplexOrder Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 420000

variable {U : Patch}

open Complex

theorem hol_anti (w : Z4) (s : Fn U) :
    hol w (antiHol w s) = ∑ i, ∑ j, cn (w i) * cn (star (w j)) * D i (B j s) := by
  simp only [hol_apply,antiHol_apply,D,B,map_sum,wir_mul,wir_cn,zero_mul,zero_add,mul_assoc]
  rw [Finset.sum_comm]

theorem anti_hol (w : Z4) (s : Fn U) :
    antiHol w (hol w s) = hol w (antiHol w s) := by
  rw [hol_anti]
  simp only [antiHol_apply,hol_apply,D,B,map_sum,wir_mul,wir_cn,zero_mul,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [wir_comm]
  ring

theorem part_const (w : Z4) (s : Fn U) (z : ℂ) :
    part w (cn z * s) = cn z * part w s := by
  rw [part_mul,part_cn,zero_mul,zero_add]

theorem rotated_sum (w : Z4) (s : Fn U) :
    part w (part w s) + part (I • w) (part (I • w) s) = 4 * hol w (antiHol w s) := by
  rw [part_rot w s,part_const,part_rot,part_split w s,part_split]
  simp only [map_sub,map_add,anti_hol]
  have h : (cn I : Fn U) * cn I = -1 := by
    apply fn_ext
    intro x
    rw [map_mul,ev_cn,I_mul_I,map_neg,map_one]
  rw [← mul_assoc,h]
  ring

theorem hol_nonpos (x : U.dom) (s : Fn U)
    (hm : IsLocalMax (fun z => (fn s z).re) (x:Z4)) (w : Z4) :
    (∑ i, ∑ j, w i * star (w j) * ev x (D i (B j s))).re ≤ 0 := by
  have h := add_nonpos (part_nonpos x s hm w) (part_nonpos x s hm (I • w))
  rw [← Complex.add_re,← map_add,rotated_sum,hol_anti] at h
  simp only [map_sum,map_mul,ev_cn,map_ofNat] at h
  have h' (z : ℂ) (hh : (4*z).re ≤ 0) : z.re ≤ 0 := by
    norm_num [Complex.mul_re] at hh
    linarith
  exact h' _ h

#print axioms hol_nonpos
end PolarVolumes.LocalLift.Calabi
