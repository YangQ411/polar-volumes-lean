import Results.EExpoBackground
noncomputable section
namespace PolarVolumes.LocalLift
open Area MeasureTheory Filter Set Transverse Sublevel Linearization Linearization.Model PolyCore Sobolev Input Lifted
open scoped Topology ContDiff Matrix MatrixOrder
open PentagonToric (Vec)
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 22000

namespace Expo
open RadialJet

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {v : ι → Vec} {F : Fan ι} {z : Plane}
    {A : Cover I Z4 Plane} {α : ℝ} {s : Set Plane}

open Transverse.Label

theorem normalized_grad (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    {q : Plane} (hq : q ∈ interior (body v z)) :
    Reference.g v F z q =
      ∑ i, (1 + Real.log (Residual.labels v z q i)) • (F.p i - z) := by
  rw [Reference.g,G,Reference.offsetGrad,← Finset.sum_add_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (1/3:ℝ) • ((1 + Real.log (3 * Residual.labels v z q i)) • normal F z i +
      (-Real.log 3) • normal F z i) = _
  rw [Real.log_mul (by norm_num) (Residual.labels_pos v F z q hq hv i).ne',← add_smul,normal,
    smul_smul,smul_smul]
  congr 1
  ring

theorem transformed_grad (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (a : LiftDomain v z s) (k : Plane → Plane) {t : Plane}
    (ht : fromCorner a.T a.q₀ t ∈ interior (body v z)) (i : Fin 2) :
    ((linearPart a.T.symm)ᵀ *ᵥ Weight.grad v F z k (fromCorner a.T a.q₀ t)) i =
      1 + Real.log (t i) + R a F k t i := by
  let q := fromCorner a.T a.q₀ t
  let m (l : ι) := (1 + Real.log (Residual.labels v z q l)) • (F.p l - z)
  let M := (linearPart a.T.symm)ᵀ
  have he (l : ι) : (M *ᵥ m l) i =
      chartRows F z a.T l i * (1 + Real.log (Residual.labels v z q l)) := by
    simp [M,m,Matrix.mulVec,chartRows,Matrix.mul_apply,Residual.rows,dotProduct,
      mul_comm,mul_assoc]
    ring
  have hi (b) : chartRows F z a.T a.i b = (Pi.single b (1:ℝ) : Plane) 0 := by
    rw [chartRows_spec v F z hv a.T a.q₀, (a.patch.matchLabels _).1, (a.patch.matchLabels _).1]
    simp [corner,fromCorner]
  have hj (b) : chartRows F z a.T a.j b = (Pi.single b (1:ℝ) : Plane) 1 := by
    rw [chartRows_spec v F z hv a.T a.q₀, (a.patch.matchLabels _).2, (a.patch.matchLabels _).2]
    simp [corner,fromCorner]
  rw [Weight.grad,normalized_grad hv ht,Matrix.mulVec_add,Pi.add_apply,R,Pi.add_apply,
    ← add_assoc]
  apply congrArg (· + (M *ᵥ k q) i)
  change (M *ᵥ (∑ l, m l)) i = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a.i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨a.patch.distinct.symm,Finset.mem_univ a.j⟩),
    Matrix.mulVec_add,Matrix.mulVec_add,Pi.add_apply,Pi.add_apply,he,he,hi,hj,
    show Residual.labels v z q a.i = t 0 from (a.patch.incident _).1,
    show Residual.labels v z q a.j = t 1 from (a.patch.incident _).2]
  have hs : (M *ᵥ ∑ l ∈ rest a.i a.j, m l) i = background a F t i := by
    change (Matrix.toLin' M (∑ l ∈ rest a.i a.j, m l)) i = _
    rw [map_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => he l
  unfold rest at hs
  rw [hs]
  fin_cases i <;> simp

#print axioms normalized_grad
#print axioms transformed_grad
end Expo
end PolarVolumes.LocalLift
