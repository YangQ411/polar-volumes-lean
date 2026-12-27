import Results.EExpoFrame
import Results.EExpoR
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

def regularPart (a : LiftDomain v z s) (h : Plane → ℝ) (t : Plane) :=
  let q := fromCorner a.T a.q₀ t
  (∑ l ∈ rest a.i a.j, Residual.labels v z q l * Real.log (Residual.labels v z q l)) + h q

def base (a : LiftDomain v z s) (F : Fan ι) (h : Plane → ℝ) (k : Plane → Plane)
    (b : ℝ) (w : Z) :=
  y w 0 + y w 1 + dot (R a F k (y w)) (y w) - regularPart a h (y w) - b

theorem potential_split (a : LiftDomain v z s) (h : Plane → ℝ) (t : Plane) :
    Reference.u v z (fromCorner a.T a.q₀ t) + h (fromCorner a.T a.q₀ t) =
      t 0 * Real.log (t 0) + t 1 * Real.log (t 1) + regularPart a h t := by
  let q := fromCorner a.T a.q₀ t
  change (∑ l, Residual.labels v z q l * Real.log (Residual.labels v z q l)) + _ = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a.i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨a.patch.distinct.symm,Finset.mem_univ a.j⟩),
    show Residual.labels v z q a.i = t 0 from (a.patch.incident _).1,
    show Residual.labels v z q a.j = t 1 from (a.patch.incident _).2]
  unfold regularPart rest
  dsimp only [q]
  ring

theorem transformed_pair (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (a : LiftDomain v z s) (k : Plane → Plane) {t : Plane}
    (ht : fromCorner a.T a.q₀ t ∈ interior (body v z)) :
    let q := fromCorner a.T a.q₀ t
    let g := Weight.grad v F z k q
    dot g q - dot g a.q₀ = t 0 + t 1 + dot (R a F k t) t +
      t 0 * Real.log (t 0) + t 1 * Real.log (t 1) := by
  intro q g
  have he : dot g q - dot g a.q₀ = ((linearPart a.T.symm)ᵀ *ᵥ g) ⬝ᵥ t := by
    rw [Matrix.mulVec_transpose,← Matrix.dotProduct_mulVec,linearPart,LinearMap.toMatrix'_mulVec]
    simp [dot,q,fromCorner,dotProduct]
    ring
  rw [he]
  dsimp only [g,q]
  simp only [dotProduct,Fin.sum_univ_two,transformed_grad hv a k ht,dot]
  ring

theorem base_relation (hv : ∀ a i, GoodCone.form (v i) a = a.1 + dot (F.p i) a.2)
    (a : LiftDomain v z s) (h : Plane → ℝ) (k : Plane → Plane)
    (dh : ∀ y ∈ body v z, HasFDerivAt h (cot (k y)) y)
    (dk : ∀ y ∈ body v z, ContDiffAt ℝ ∞ k y)
    (hd : ∀ y ∈ body v z, 0 < Weight.disc v F z (fderiv ℝ k) y)
    (height : ∀ i, (v i).2.2 = 1) (hk : IsCompact (body v z)) (b : ℝ)
    (w : Z) (hw : liftPoint a.T a.q₀ w ∈ interior (body v z)) :
    let U := Weight.asBarrier v F z h k hv dh dk hd height hk
    let q := liftPoint a.T a.q₀ w
    base a F h k b w = U.ψ (U.g q) - b - dot (U.g q) a.q₀ := by
  intro U q
  have hq : q ∈ interior (body v z) := hw
  have he := transformed_pair hv a k (t:=y w) hw
  change dot (U.g q) q - dot (U.g q) a.q₀ = _ at he
  have hp : U.u q = _ := potential_split a h (y w)
  change _ = dot (U.g q) (U.q (U.g q)) - U.u (U.q (U.g q)) - b - dot (U.g q) a.q₀
  rw [U.left q hq,hp,base]
  linarith

#print axioms base_relation
end Expo
end PolarVolumes.LocalLift
