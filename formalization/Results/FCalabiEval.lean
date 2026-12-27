import Results.FCalabiBounds
import Results.FCalabiPair
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000

variable {U : Patch}

variable (x : U.dom)
def atF (X : Fam (Fn U)) : Fam ℂ := fun i => atM x (X i)

theorem at_entry (A : Mat U) (i j : Ix) : atM x A i j = ev x (A i j) := rfl

theorem at_mul (A B : Mat U) : atM x (A*B) = atM x A * atM x B :=
  map_mul ((ev x).mapMatrix) A B

theorem at_star (A : Mat U) : atM x Aᴴ = (atM x A)ᴴ := by
  apply Matrix.ext; intros; rfl

theorem at_trace (A : Mat U) : ev x A.trace = (atM x A).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,map_sum,at_entry]

theorem at_pair (G H : Mat U) (X Y : Fam (Fn U)) :
    ev x (pair G H X Y) = pair (atM x G) (atM x H) (atF x X) (atF x Y) := by
  simp only [pair,map_sum,map_mul,at_trace,at_mul,at_star,atF,at_entry]

theorem at_lower (G H P : Mat U) (Q X : Fam (Fn U)) :
    ev x (lower G H P Q X) =
      lower (atM x G) (atM x H) (atM x P) (atF x Q) (atF x X) := by
  have h : atF x (forcing H P Q X) = forcing (atM x H) (atM x P) (atF x Q) (atF x X) := by
    funext i
    simp only [atF,forcing,atM,map_sub,map_mul]
  have k : atF x (correction H P Q X) = correction (atM x H) (atM x P) (atF x Q) (atF x X) := by
    funext i
    have hs (a : Fn U) (M : Mat U) : (ev x).mapMatrix (a • M) = ev x a • atM x M := by
      apply Matrix.ext; intro j k
      exact map_mul (ev x) a (M j k)
    simp only [atF,correction,forcing,atM,map_sub,map_add,map_mul,map_sum,hs]
    rfl
  rw [lower,map_add,at_pair,at_pair,h,k]
  rfl

theorem at_gain (G H : Mat U) (X : Fam (Fn U)) :
    ev x (traceGain G H X) = traceGain (atM x G) (atM x H) (atF x X) := by
  simp only [traceGain,map_sum,map_mul,at_trace,at_mul,at_star,atF,at_entry]

theorem at_frame (G H : Mat U) (X : Ix → Fam (Fn U)) :
    ev x (frameSq G H X) = frameSq (atM x G) (atM x H) (fun a => atF x (X a)) := by
  simp only [frameSq,map_sum,map_mul,at_pair,at_entry]

theorem at_dual (G H : Mat U) (X : Ix → Fam (Fn U)) :
    ev x (dualSq G H X) = dualSq (atM x G) (atM x H) (fun a => atF x (X a)) := by
  simp only [dualSq,map_sum,map_mul,at_pair,at_entry]

end PolarVolumes.LocalLift.Calabi
