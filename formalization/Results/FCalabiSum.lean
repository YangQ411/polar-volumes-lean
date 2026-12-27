import Results.FCalabiStar
import Results.FCalabiRicci
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}
namespace Metric
variable (m : Metric U)



theorem pair_plus (X Y Z : Fam (Fn U)) :
    pair m.G m.H X (Y+Z) = pair m.G m.H X Y + pair m.G m.H X Z := by
  simp only [pair,Pi.add_apply, Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,mul_add,
    Finset.sum_add_distrib]

theorem pair_smul (X Y : Fam (Fn U)) (k : Fn U) :
    pair m.G m.H X (k • Y) = k * pair m.G m.H X Y := by
  simp only [pair,Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem pair_first (X Y Z : Fam (Fn U)) (k l : Fn U) :
    pair m.G m.H (k • X + l • Y) Z =
      star k * pair m.G m.H X Z + star l * pair m.G m.H Y Z := by
  rw [← m.star_pair, m.pair_plus,m.pair_smul,m.pair_smul,star_add,star_mul,star_mul,
    m.star_pair,m.star_pair]
  ring

def foldF (X : Ix → Ix → Fam (Fn U)) : Fam (Fn U) :=
  fun i => m.avg (fun a b => X a b i)

theorem pair_sum (X : Fam (Fn U)) (Y : Ix → Ix → Fam (Fn U)) :
    pair m.G m.H X (m.foldF Y) =
      ∑ a, ∑ b, m.H a b * pair m.G m.H X (Y a b) := by
  have hd : m.foldF Y = ∑ a, ∑ b, m.H a b • Y a b := by
    funext i
    simp only [foldF,avg,Finset.sum_apply,Pi.smul_apply]
  have hh (W : Ix → Fam (Fn U)) :
      pair m.G m.H X (∑ a, W a) = ∑ a, pair m.G m.H X (W a) := by
    simp only [Ix,Fin.sum_univ_two,m.pair_plus]
  rw [hd]
  simp only [hh,m.pair_smul]

theorem sum_pair (X : Fam (Fn U)) (Y : Ix → Ix → Fam (Fn U)) :
    pair m.G m.H (m.foldF Y) X =
      ∑ a, ∑ b, m.H a b * pair m.G m.H (Y b a) X := by
  rw [← m.star_pair,m.pair_sum]
  simp only [star_sum,star_mul,m.starH,m.star_pair]
  rw [Finset.sum_comm]
  simp only [mul_comm]
end Metric
end PolarVolumes.LocalLift.Calabi
