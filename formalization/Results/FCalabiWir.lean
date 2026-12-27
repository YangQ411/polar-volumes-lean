import Results.FCalabiField
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}

open Complex
def wir (i : Ix) (z : ℂ) : Fn U →+ Fn U :=
  AddMonoidHom.mk' (fun f => cn (2:ℂ)⁻¹ * (part (axis (i,0)) f + cn z * part (axis (i,1)) f))
    (fun x y => by simp only [map_add];ring)

abbrev D (i : Ix) : Fn U →+ Fn U := wir i (-I)
abbrev B (i : Ix) : Fn U →+ Fn U := wir i I

theorem wir_apply (i : Ix) (z : ℂ) (f : Fn U) :
    wir i z f = cn (2:ℂ)⁻¹ * (part (axis (i,0)) f + cn z * part (axis (i,1)) f) := rfl

@[simp] theorem wir_cn (i : Ix) (z a : ℂ) : wir i z (cn a : Fn U) = 0 := by
  simp [wir_apply]

theorem wir_mul (i : Ix) (z : ℂ) (f g : Fn U) :
    wir i z (f*g) = wir i z f * g + f * wir i z g := by
  simp only [wir_apply,part_mul]
  ring

theorem wir_comm (i j : Ix) (z w : ℂ) (f : Fn U) :
    wir i z (wir j w f) = wir j w (wir i z f) := by
  simp only [wir_apply,part_mul,part_cn,map_add,zero_mul,zero_add]
  rw [part_swap (axis (i,0)) (axis (j,0)),part_swap (axis (i,0)) (axis (j,1)),
    part_swap (axis (i,1)) (axis (j,0)),part_swap (axis (i,1)) (axis (j,1))]
  ring

theorem star_cn (a : ℂ) : star (cn a : Fn U) = cn (star a) := rfl
theorem D_star (i : Ix) (f : Fn U) : D i (star f) = star (B i f) := by
  simp only [D,B,wir_apply,part_star,star_mul,star_add,star_cn,star_def,map_inv₀,map_ofNat,conj_I]
  ring
theorem B_star (i : Ix) (f : Fn U) : B i (star f) = star (D i f) := by
  rw [← star_star (B i _),← D_star,star_star]
end PolarVolumes.LocalLift.Calabi
