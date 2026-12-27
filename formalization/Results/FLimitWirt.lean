import Results.FCalabiWir
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped ComplexOrder Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 420000

variable {U : Patch}

open Complex

def hol (w : Z4) : Fn U →+ Fn U :=
  AddMonoidHom.mk' (fun s => ∑ i, cn (w i) * D i s)
    (fun f g => by simp only [map_add,mul_add,Finset.sum_add_distrib])

def antiHol (w : Z4) : Fn U →+ Fn U :=
  AddMonoidHom.mk' (fun s => ∑ i, cn (star (w i)) * B i s)
    (fun f g => by simp only [map_add,mul_add,Finset.sum_add_distrib])

theorem hol_apply (w : Z4) (s : Fn U) : hol w s = ∑ i, cn (w i) * D i s := rfl
theorem antiHol_apply (w : Z4) (s : Fn U) :
    antiHol w s = ∑ i, cn (star (w i)) * B i s := rfl

theorem part_split (w : Z4) (s : Fn U) : part w s = hol w s + antiHol w s := by
  apply fn_ext
  intro x
  have hw : w = ∑ i : Ix, ((w i).re • axis (i,0) + (w i).im • axis (i,1)) := by
    ext j : 1
    fin_cases j <;> simp [axis,Pi.single_apply,Complex.real_smul,Complex.re_add_im]
  rw [ev_part]
  conv_lhs => rw [hw]
  simp only [hol_apply,antiHol_apply,D,B,wir_apply,map_add,map_sum,map_mul,ev_cn,ev_part,
    map_smul,Complex.real_smul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : ((w i).re:ℂ) = (w i + star (w i)) / 2 := by
    rw [star_def,Complex.add_conj]; push_cast; ring
  have h₂ : ((w i).im:ℂ) = (w i - star (w i)) * (-I) / 2 := by
    rw [star_def,Complex.sub_conj]
    push_cast
    linear_combination (w i).im * I_sq
  rw [h₁,h₂]
  ring

theorem part_rot (w : Z4) (s : Fn U) : part (I • w) s = cn I * (hol w s - antiHol w s) := by
  rw [part_split,hol_apply,antiHol_apply,hol_apply,antiHol_apply]
  simp only [Pi.smul_apply,smul_eq_mul,star_mul,star_def,conj_I]
  apply fn_ext
  intro x
  simp only [map_sum,map_mul,map_sub,map_add,ev_cn,mul_sub,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms part_split
#print axioms part_rot
end PolarVolumes.LocalLift.Calabi
