import Results.FMetricEntry
import Results.FMetricLog
import Mathlib.LinearAlgebra.Matrix.Adjugate
noncomputable section
namespace PolarVolumes.LocalLift.Calabi
open Filter Set
open scoped Topology ContDiff Matrix BigOperators
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 320000
variable {U : Patch}


/-- The actual real potential in a fixed logarithmic chart yields the smooth matrix
and connection equations. The row index denotes the antiholomorphic derivative. -/
theorem metric_of_potential (u L : Z4 → ℝ)
    (hu : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ u x)
    (hL : ∀ x ∈ U.dom, ContDiffAt ℝ ∞ L x)
    (hD : ∀ x ∈ U.dom, 0 < OpenPath.determinant (Expo.complexHess u x))
    (he : ∀ x ∈ U.dom, Real.log (OpenPath.determinant (Expo.complexHess u x)) = L x) :
    ∃ m : Metric U, (∀ i j, m.G i j = B i (D j (rlift u hu))) ∧
      (∀ (x : U.dom) i j, ev x (m.G i j) = OpenPath.matrix (Expo.complexHess u x) j i) ∧
      ∀ j i, m.P j i = B j (D i (rlift L hL)) := by
  let G : Mat U := Matrix.of (fun i j => B i (D j (rlift u hu)))
  have hG (x : U.dom) (i j : Ix) :
      ev x (G i j) = OpenPath.matrix (Expo.complexHess u x) j i := ev_entry x u hu i j
  have hdet : G.det = rlift (fun x => Real.exp (L x)) (fun x hx => (hL x hx).exp) := by
    apply fn_ext
    intro x
    rw [ev_rlift,← he x x.property,Real.exp_log (hD _ x.property),← OpenPath.determinant_eq]
    simp only [Matrix.det_fin_two,map_sub,map_mul,hG]
    rw [mul_comm (OpenPath.matrix _ 1 0)]
  let E : Fn U := rlift (fun x => Real.exp (-L x)) (fun x hx => (hL x hx).neg.exp)
  have hinv : E * G.det = 1 := by
    apply fn_ext
    intro x
    rw [map_mul,map_one,hdet,ev_rlift]
    rw [ev_rlift,← Complex.ofReal_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
  have hsym : Gᴴ = G := by
    apply Matrix.ext
    intro i j
    change star (B j (D i (rlift u hu))) = B i (D j (rlift u hu))
    rw [← D_star, ← B_star, star_rlift]
    exact wir_comm j i _ _ _
  have ht (i j k : Ix) : D i (G j k) = D k (G j i) := by
    simp only [G,Matrix.of_apply,D,B]
    rw [wir_comm i j,wir_comm i k,wir_comm k j]
  let m : Metric U := {
    G := G
    H := E • G.adjugate
    gh := by rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,hinv,one_smul]
    hg := by rw [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,hinv,one_smul]
    sym := hsym
    pot := ht }
  exact ⟨m,fun _ _ => rfl,hG,m.log_det L hL hdet⟩

#print axioms metric_of_potential
end PolarVolumes.LocalLift.Calabi